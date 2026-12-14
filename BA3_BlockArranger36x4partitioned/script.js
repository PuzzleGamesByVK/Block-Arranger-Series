/**
 * BLOCK ARRANGER 36x4 - TRIANGLE PERIMETER EDITION (40px Base Square Scale)
 * 6x6 square grid divided into 4 right-angled isosceles triangles per square (144 cells).
 * Precision 1:1 SVG Pointer Drag & Drop with Locked Snap-Target Synchronization.
 */

const SVG_NS = 'http://www.w3.org/2000/svg';
const GRID_SIZE = 6;
const CELL_SIZE = 40; // Each square cell is 40x40px, subdivided into 4 triangles
const SUB_COUNT = 4;  // 0: Top, 1: Right, 2: Bottom, 3: Left

const PALETTE = [
  '#ef4444', '#f97316', '#f59e0b', '#38bdf8',
  '#3b82f6', '#8b5cf6', '#ec4899', '#e11d48',
  '#eab308', '#14b8a6', '#a855f7', '#fb7185'
];

// Normalized triangle vertices inside a [0..1, 0..1] square cell
const TRI_VERTICES = {
  0: [[0, 0], [1, 0], [0.5, 0.5]], // Top
  1: [[1, 0], [1, 1], [0.5, 0.5]], // Right
  2: [[1, 1], [0, 1], [0.5, 0.5]], // Bottom
  3: [[0, 1], [0, 0], [0.5, 0.5]]  // Left
};

// Centroids inside a [0..1, 0..1] square cell (used to place optional face details)
const TRI_CENTROIDS = {
  0: [0.5, 0.18],
  1: [0.82, 0.5],
  2: [0.5, 0.82],
  3: [0.18, 0.5]
};

// Game State
let pieceCount = 6;
// 3D occupancy matrix: gridMatrix[r][c][sub] = pieceId | null
let gridMatrix = createEmptyTriMatrix();
// 3D SVG <polygon> lookup: triElements[r][c][sub]
let triElements = createEmptyTriMatrix();
let pieces = [];
let placedPiecesMap = new Map();
let moveCount = 0;
let timerInterval = null;
let secondsElapsed = 0;
let isGameActive = false;

// Dragging & Synchronized Snap State
let activeDragPiece = null;
let dragElement = null;
let grabOffsetX = 0;
let grabOffsetY = 0;
let lastSnapTarget = null; // Stores exact { row, col } aligned with green live preview

// DOM Elements
const boardGrid = document.getElementById('boardGrid');
const boardSvg = document.getElementById('boardSvg');
const dockContainers = [
  document.getElementById('dockTop'),
  document.getElementById('dockRight'),
  document.getElementById('dockBottom'),
  document.getElementById('dockLeft')
];
const pieceCountSelect = document.getElementById('pieceCountSelect');
const timerText = document.getElementById('timerText');
const movesText = document.getElementById('movesText');
const btnNewGame = document.getElementById('btnNewGame');
const btnRestartGame = document.getElementById('btnRestartGame');
const btnSolve = document.getElementById('btnSolve');
const victoryModal = document.getElementById('victoryModal');
const victoryDesc = document.getElementById('victoryDesc');
const btnModalRestart = document.getElementById('btnModalRestart');
const btnModalNext = document.getElementById('btnModalNext');

function createEmptyTriMatrix() {
  return Array.from({ length: GRID_SIZE }, () =>
    Array.from({ length: GRID_SIZE }, () => Array(SUB_COUNT).fill(null))
  );
}

/**
 * Convert (col, row, sub) into an SVG polygon points string at CELL_SIZE scale
 */
function getTrianglePointsString(col, row, sub) {
  const verts = TRI_VERTICES[sub];
  return verts
    .map(([vx, vy]) => `${(col + vx) * CELL_SIZE},${(row + vy) * CELL_SIZE}`)
    .join(' ');
}

/**
 * Initialize 6x6x4 SVG Triangle Grid inside the Wooden Board
 */
function initBoardDOM() {
  boardSvg.innerHTML = '';
  triElements = createEmptyTriMatrix();

  // Layer 1: 144 interactive preview triangle cells
  for (let r = 0; r < GRID_SIZE; r++) {
    for (let c = 0; c < GRID_SIZE; c++) {
      for (let sub = 0; sub < SUB_COUNT; sub++) {
        const poly = document.createElementNS(SVG_NS, 'polygon');
        poly.setAttribute('points', getTrianglePointsString(c, r, sub));
        poly.setAttribute('class', 'tri-cell');
        poly.dataset.row = r;
        poly.dataset.col = c;
        poly.dataset.sub = sub;
        boardSvg.appendChild(poly);
        triElements[r][c][sub] = poly;
      }
    }
  }

  // Layer 2: Crisp 6x6 square grid boundary lines over the diagonals
  for (let r = 0; r < GRID_SIZE; r++) {
    for (let c = 0; c < GRID_SIZE; c++) {
      const rect = document.createElementNS(SVG_NS, 'rect');
      rect.setAttribute('x', c * CELL_SIZE);
      rect.setAttribute('y', r * CELL_SIZE);
      rect.setAttribute('width', CELL_SIZE);
      rect.setAttribute('height', CELL_SIZE);
      rect.setAttribute('class', 'square-frame');
      boardSvg.appendChild(rect);
    }
  }
}

/**
 * Return up to 3 edge-adjacent triangle neighbors for (r, c, sub)
 */
function getTriangleNeighbors(r, c, sub) {
  const neighbors = [];

  // 2 edge-adjacent triangles inside the same square cell
  const sameSquareAdj = {
    0: [3, 1],
    1: [0, 2],
    2: [1, 3],
    3: [2, 0]
  };
  for (const adjSub of sameSquareAdj[sub]) {
    neighbors.push({ r, c, sub: adjSub });
  }

  // 1 outer-edge neighbor in the adjacent square cell
  const outerStep = {
    0: { dr: -1, dc: 0, oppSub: 2 },
    1: { dr: 0, dc: 1, oppSub: 3 },
    2: { dr: 1, dc: 0, oppSub: 0 },
    3: { dr: 0, dc: -1, oppSub: 1 }
  }[sub];

  const nr = r + outerStep.dr;
  const nc = c + outerStep.dc;
  if (nr >= 0 && nr < GRID_SIZE && nc >= 0 && nc < GRID_SIZE) {
    neighbors.push({ r: nr, c: nc, sub: outerStep.oppSub });
  }

  return neighbors;
}

/**
 * CUSTOM RANDOMIZED TRIANGLE REGION-GROWING ALGORITHM
 * Partitions all 144 triangles (36 squares x 4) into N contiguous pieces with zero gaps.
 */
function generateBoardPartition(numPieces) {
  const grid = createEmptyTriMatrix();
  const seeds = [];

  // Step 1: Place N unique random seed triangles
  while (seeds.length < numPieces) {
    const r = Math.floor(Math.random() * GRID_SIZE);
    const c = Math.floor(Math.random() * GRID_SIZE);
    const sub = Math.floor(Math.random() * SUB_COUNT);
    if (!seeds.some(s => s.r === r && s.c === c && s.sub === sub)) {
      const id = seeds.length;
      seeds.push({ r, c, sub, id });
      grid[r][c][sub] = id;
    }
  }

  const queues = seeds.map(s => [{ r: s.r, c: s.c, sub: s.sub }]);
  let filledCount = numPieces;
  const totalTriangles = GRID_SIZE * GRID_SIZE * SUB_COUNT;

  // Step 2: Randomized Wavefront Expansion across edge-adjacent triangles
  while (filledCount < totalTriangles) {
    let anyExpanded = false;
    for (let i = 0; i < numPieces; i++) {
      if (queues[i].length === 0) continue;

      const currIndex = Math.floor(Math.random() * queues[i].length);
      const curr = queues[i][currIndex];

      const validNeighbors = getTriangleNeighbors(curr.r, curr.c, curr.sub).filter(
        n => grid[n.r][n.c][n.sub] === null
      );

      if (validNeighbors.length > 0) {
        const chosen = validNeighbors[Math.floor(Math.random() * validNeighbors.length)];
        grid[chosen.r][chosen.c][chosen.sub] = i;
        queues[i].push(chosen);
        filledCount++;
        anyExpanded = true;
      } else {
        queues[i].splice(currIndex, 1);
      }
    }

    // Step 3: Orphan Triangle Repair Pass
    if (!anyExpanded && filledCount < totalTriangles) {
      for (let r = 0; r < GRID_SIZE; r++) {
        for (let c = 0; c < GRID_SIZE; c++) {
          for (let sub = 0; sub < SUB_COUNT; sub++) {
            if (grid[r][c][sub] !== null) continue;
            const adj = getTriangleNeighbors(r, c, sub).find(
              n => grid[n.r][n.c][n.sub] !== null
            );
            if (adj) {
              grid[r][c][sub] = grid[adj.r][adj.c][adj.sub];
              filledCount++;
            }
          }
        }
      }
    }
  }

  // Step 4: Normalize piece triangle coordinates to local square bounding box (0,0)
  const pieceShapes = Array.from({ length: numPieces }, () => []);
  for (let r = 0; r < GRID_SIZE; r++) {
    for (let c = 0; c < GRID_SIZE; c++) {
      for (let sub = 0; sub < SUB_COUNT; sub++) {
        pieceShapes[grid[r][c][sub]].push({ r, c, sub });
      }
    }
  }

  return pieceShapes.map((cells, idx) => {
    const minR = Math.min(...cells.map(cell => cell.r));
    const minC = Math.min(...cells.map(cell => cell.c));
    const normalizedCells = cells.map(cell => ({
      r: cell.r - minR,
      c: cell.c - minC,
      sub: cell.sub
    }));

    return {
      id: idx,
      color: PALETTE[idx % PALETTE.length],
      cells: normalizedCells,
      targetR: minR,
      targetC: minC,
      width: Math.max(...normalizedCells.map(cell => cell.c)) + 1,
      height: Math.max(...normalizedCells.map(cell => cell.r)) + 1,
      homeDockIndex: idx % dockContainers.length
    };
  });
}

/**
 * Start a New Game Session
 */
function startNewGame() {
  gridMatrix = createEmptyTriMatrix();
  placedPiecesMap.clear();
  clearGridPreview();

  boardGrid.querySelectorAll('.puzzle-piece').forEach(el => el.remove());
  dockContainers.forEach(dock => (dock.innerHTML = ''));

  moveCount = 0;
  movesText.textContent = '0';
  resetTimer();

  pieces = generateBoardPartition(pieceCount);

  pieces.forEach(piece => {
    const pieceEl = createPieceElement(piece, false);
    dockContainers[piece.homeDockIndex].appendChild(pieceEl);
  });

  startTimer();
  isGameActive = true;
}

/**
 * Restart Current Puzzle Session
 */
function restartGame() {
  moveCount = 0;
  movesText.textContent = '0';
  resetTimer();

  gridMatrix = createEmptyTriMatrix();
  placedPiecesMap.clear();
  clearGridPreview();

  pieces.forEach(piece => {
    const pieceEl = document.querySelector(`.puzzle-piece[data-piece-id="${piece.id}"]`);
    if (pieceEl) {
      pieceEl.classList.remove('is-placed', 'is-dragging');
      pieceEl.style.position = 'relative';
      pieceEl.style.left = 'auto';
      pieceEl.style.top = 'auto';
      dockContainers[piece.homeDockIndex].appendChild(pieceEl);
    }
  });

  startTimer();
  isGameActive = true;
}

/**
 * Build an SVG-based Triangle Piece DOM Element (40px per base square)
 */
function createPieceElement(piece, isPlaced = false) {
  const pieceEl = document.createElement('div');
  pieceEl.className = `puzzle-piece ${isPlaced ? 'is-placed' : ''}`;
  pieceEl.dataset.pieceId = piece.id;

  const pxWidth = piece.width * CELL_SIZE;
  const pxHeight = piece.height * CELL_SIZE;
  pieceEl.style.width = `${pxWidth}px`;
  pieceEl.style.height = `${pxHeight}px`;

  const svg = document.createElementNS(SVG_NS, 'svg');
  svg.setAttribute('width', pxWidth);
  svg.setAttribute('height', pxHeight);
  svg.setAttribute('viewBox', `0 0 ${pxWidth} ${pxHeight}`);

  // Group cells by local square (r, c) so full squares can also get a clean face
  const squareGroups = new Map();
  piece.cells.forEach(cell => {
    const key = `${cell.r},${cell.c}`;
    if (!squareGroups.has(key)) squareGroups.set(key, []);
    squareGroups.get(key).push(cell.sub);

    const poly = document.createElementNS(SVG_NS, 'polygon');
    poly.setAttribute('points', getTrianglePointsString(cell.c, cell.r, cell.sub));
    poly.setAttribute('fill', piece.color);
    poly.setAttribute('stroke', 'rgba(15, 23, 42, 0.38)');
    poly.setAttribute('stroke-width', '0.9');
    poly.setAttribute('class', 'piece-tri');
    poly.addEventListener('pointerdown', (e) => onPointerDown(e, pieceEl));
    svg.appendChild(poly);
  });

  // Add cute eyes on a full 4-triangle square if present, otherwise on the first triangle
  let faceSquare = null;
  for (const [key, subs] of squareGroups.entries()) {
    if (subs.length === 4) {
      const [sr, sc] = key.split(',').map(Number);
      faceSquare = { r: sr, c: sc, full: true };
      break;
    }
  }
  if (!faceSquare && piece.cells.length > 0) {
    faceSquare = { r: piece.cells[0].r, c: piece.cells[0].c, sub: piece.cells[0].sub, full: false };
  }

  if (faceSquare) {
    const faceGroup = document.createElementNS(SVG_NS, 'g');
    faceGroup.setAttribute('class', 'piece-face');

    if (faceSquare.full) {
      const cx = (faceSquare.c + 0.5) * CELL_SIZE;
      const cy = (faceSquare.r + 0.42) * CELL_SIZE;
      faceGroup.innerHTML = `
        <circle cx="${cx - 6}" cy="${cy}" r="3" fill="#ffffff" />
        <circle cx="${cx - 6}" cy="${cy}" r="1.5" fill="#0f172a" />
        <circle cx="${cx + 6}" cy="${cy}" r="3" fill="#ffffff" />
        <circle cx="${cx + 6}" cy="${cy}" r="1.5" fill="#0f172a" />
        <rect x="${cx - 2.5}" y="${cy + 6}" width="5" height="3.5" rx="1.5" fill="#0f172a" />
      `;
    } else {
      const [nx, ny] = TRI_CENTROIDS[faceSquare.sub];
      const cx = (faceSquare.c + nx) * CELL_SIZE;
      const cy = (faceSquare.r + ny) * CELL_SIZE;
      faceGroup.innerHTML = `
        <circle cx="${cx - 3.2}" cy="${cy}" r="2.2" fill="#ffffff" />
        <circle cx="${cx - 3.2}" cy="${cy}" r="1.1" fill="#0f172a" />
        <circle cx="${cx + 3.2}" cy="${cy}" r="2.2" fill="#ffffff" />
        <circle cx="${cx + 3.2}" cy="${cy}" r="1.1" fill="#0f172a" />
      `;
    }

    svg.appendChild(faceGroup);
  }

  pieceEl.appendChild(svg);
  return pieceEl;
}

/**
 * Compute target (row, col) square anchor on the 240x240 boardGrid with edge tolerance
 */
function computeSnapTarget(clientX, clientY, piece) {
  const boardRect = boardGrid.getBoundingClientRect();
  const pieceLeft = clientX - grabOffsetX;
  const pieceTop = clientY - grabOffsetY;
  const pieceRight = pieceLeft + piece.width * CELL_SIZE;
  const pieceBottom = pieceTop + piece.height * CELL_SIZE;

  const margin = 20;
  const overlapsBoard =
    pieceRight > boardRect.left - margin &&
    pieceLeft < boardRect.right + margin &&
    pieceBottom > boardRect.top - margin &&
    pieceTop < boardRect.bottom + margin;

  if (!overlapsBoard) return null;

  let targetCol = Math.round((pieceLeft - boardRect.left) / CELL_SIZE);
  let targetRow = Math.round((pieceTop - boardRect.top) / CELL_SIZE);

  // Clamp within valid grid bounds when dropped close to the wooden frame
  const maxCol = GRID_SIZE - piece.width;
  const maxRow = GRID_SIZE - piece.height;

  if (targetCol < 0 && pieceLeft - boardRect.left >= -margin) targetCol = 0;
  if (targetCol > maxCol && pieceRight - boardRect.right <= margin) targetCol = maxCol;
  if (targetRow < 0 && pieceTop - boardRect.top >= -margin) targetRow = 0;
  if (targetRow > maxRow && pieceBottom - boardRect.bottom <= margin) targetRow = maxRow;

  return { row: targetRow, col: targetCol };
}

/**
 * Live Grid Highlight Preview Helpers (Triangle Level)
 */
function clearGridPreview() {
  lastSnapTarget = null;
  for (let r = 0; r < GRID_SIZE; r++) {
    for (let c = 0; c < GRID_SIZE; c++) {
      for (let sub = 0; sub < SUB_COUNT; sub++) {
        triElements[r][c][sub].classList.remove('preview-valid', 'preview-invalid');
      }
    }
  }
}

function updateGridPreview(clientX, clientY, piece) {
  clearGridPreview();
  const snap = computeSnapTarget(clientX, clientY, piece);
  if (!snap) return;

  lastSnapTarget = snap;
  const isValid = canPlacePiece(piece, snap.row, snap.col);
  const highlightClass = isValid ? 'preview-valid' : 'preview-invalid';

  for (const cell of piece.cells) {
    const r = snap.row + cell.r;
    const c = snap.col + cell.c;
    if (r >= 0 && r < GRID_SIZE && c >= 0 && c < GRID_SIZE) {
      triElements[r][c][cell.sub].classList.add(highlightClass);
    }
  }
}

/**
 * POINTER DRAG & DROP HANDLERS (Window-level tracking, zero coordinate drift)
 */
function onPointerDown(e, pieceEl) {
  if (!isGameActive) return;
  e.preventDefault();
  e.stopPropagation();

  const pieceId = parseInt(pieceEl.dataset.pieceId, 10);
  activeDragPiece = pieces.find(p => p.id === pieceId);
  dragElement = pieceEl;

  const rect = pieceEl.getBoundingClientRect();
  grabOffsetX = e.clientX - rect.left;
  grabOffsetY = e.clientY - rect.top;

  // If lifted from the board, clear its occupied triangle cells
  if (placedPiecesMap.has(pieceId)) {
    const placedInfo = placedPiecesMap.get(pieceId);
    clearPieceFromMatrix(activeDragPiece, placedInfo.r, placedInfo.c);
    placedPiecesMap.delete(pieceId);
  }

  pieceEl.classList.add('is-dragging');
  document.body.appendChild(pieceEl);
  updateDragPosition(e.clientX, e.clientY);
  updateGridPreview(e.clientX, e.clientY, activeDragPiece);

  window.addEventListener('pointermove', onPointerMove);
  window.addEventListener('pointerup', onPointerUp);
  window.addEventListener('pointercancel', onPointerUp);
}

function onPointerMove(e) {
  if (!dragElement || !activeDragPiece) return;
  e.preventDefault();
  updateDragPosition(e.clientX, e.clientY);
  updateGridPreview(e.clientX, e.clientY, activeDragPiece);
}

function updateDragPosition(clientX, clientY) {
  dragElement.style.left = `${clientX - grabOffsetX}px`;
  dragElement.style.top = `${clientY - grabOffsetY}px`;
}

function onPointerUp(e) {
  if (!dragElement || !activeDragPiece) return;

  window.removeEventListener('pointermove', onPointerMove);
  window.removeEventListener('pointerup', onPointerUp);
  window.removeEventListener('pointercancel', onPointerUp);

  const snap = lastSnapTarget || computeSnapTarget(e.clientX, e.clientY, activeDragPiece);

  clearGridPreview();
  dragElement.classList.remove('is-dragging');

  if (snap && canPlacePiece(activeDragPiece, snap.row, snap.col)) {
    placePieceOnBoard(dragElement, activeDragPiece, snap.row, snap.col);
    incrementMoves();
    checkVictoryCondition();
  } else {
    returnPieceToHomeDock(dragElement, activeDragPiece);
  }

  dragElement = null;
  activeDragPiece = null;
}

/**
 * Board Matrix Validation & Placement Helpers (Triangle Level)
 */
function canPlacePiece(piece, startRow, startCol) {
  for (const cell of piece.cells) {
    const r = startRow + cell.r;
    const c = startCol + cell.c;
    if (r < 0 || r >= GRID_SIZE || c < 0 || c >= GRID_SIZE) return false;
    if (gridMatrix[r][c][cell.sub] !== null) return false;
  }
  return true;
}

function placePieceOnBoard(element, piece, startRow, startCol) {
  for (const cell of piece.cells) {
    gridMatrix[startRow + cell.r][startCol + cell.c][cell.sub] = piece.id;
  }

  placedPiecesMap.set(piece.id, { r: startRow, c: startCol });

  element.classList.add('is-placed');
  element.style.position = 'absolute';
  element.style.left = `${startCol * CELL_SIZE}px`;
  element.style.top = `${startRow * CELL_SIZE}px`;
  boardGrid.appendChild(element);
}

function clearPieceFromMatrix(piece, startRow, startCol) {
  for (const cell of piece.cells) {
    gridMatrix[startRow + cell.r][startCol + cell.c][cell.sub] = null;
  }
}

function returnPieceToHomeDock(element, piece) {
  element.classList.remove('is-placed');
  element.style.position = 'relative';
  element.style.left = 'auto';
  element.style.top = 'auto';
  dockContainers[piece.homeDockIndex].appendChild(element);
}

function incrementMoves() {
  moveCount++;
  movesText.textContent = moveCount;
}

/**
 * Victory Condition & Auto-Solve
 */
function checkVictoryCondition() {
  if (placedPiecesMap.size === pieceCount) {
    stopTimer();
    isGameActive = false;
    victoryDesc.textContent = `Completed in ${timerText.textContent} with ${moveCount} moves!`;
    victoryModal.classList.add('active');
  }
}

function autoSolvePuzzle() {
  if (!isGameActive) return;

  gridMatrix = createEmptyTriMatrix();
  placedPiecesMap.clear();
  clearGridPreview();

  pieces.forEach(piece => {
    let pieceEl = document.querySelector(`.puzzle-piece[data-piece-id="${piece.id}"]`);
    if (!pieceEl) {
      pieceEl = createPieceElement(piece, true);
    }
    placePieceOnBoard(pieceEl, piece, piece.targetR, piece.targetC);
  });

  checkVictoryCondition();
}

/**
 * Timer Controls
 */
function startTimer() {
  resetTimer();
  timerInterval = setInterval(() => {
    secondsElapsed++;
    const mins = String(Math.floor(secondsElapsed / 60)).padStart(2, '0');
    const secs = String(secondsElapsed % 60).padStart(2, '0');
    timerText.textContent = `${mins}:${secs}`;
  }, 1000);
}

function stopTimer() {
  if (timerInterval) clearInterval(timerInterval);
}

function resetTimer() {
  stopTimer();
  secondsElapsed = 0;
  timerText.textContent = '00:00';
}

// Event Listeners
pieceCountSelect.addEventListener('change', (e) => {
  pieceCount = parseInt(e.target.value, 10);
  startNewGame();
});

btnNewGame.addEventListener('click', startNewGame);
btnRestartGame.addEventListener('click', restartGame);
btnSolve.addEventListener('click', autoSolvePuzzle);
btnModalRestart.addEventListener('click', () => {
  victoryModal.classList.remove('active');
  restartGame();
});
btnModalNext.addEventListener('click', () => {
  victoryModal.classList.remove('active');
  startNewGame();
});

// Boot Game
initBoardDOM();
startNewGame();