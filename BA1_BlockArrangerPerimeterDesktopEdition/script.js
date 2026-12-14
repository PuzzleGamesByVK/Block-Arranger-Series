/**
 * BLOCK ARRANGER - DESKTOP PERIMETER EDITION (40px Grid Scale)
 * Precision 1:1 Pointer Drag & Drop with Locked Snap-Target Synchronization
 * so the dropped piece always lands on the exact highlighted green cells.
 */
//CHECK OUT https://codepen.io/gerasimos_i/pen/EayjNBV
//...MOBILE VERSION OF THE GAME 
//AND THE LATEST VARIANT ... HEX BLOCK ARANGER
const GRID_SIZE = 6;
const CELL_SIZE = 40; // Strict 40px x 40px base cell size
const PALETTE = [
  '#ef4444', '#f97316', '#f59e0b', '#10b981',
  '#3b82f6', '#5f7161', '#8b5cf6', '#ec4899',
  '#b3b142', '#812a5d'
];

// Game State
let pieceCount = 5;
let gridMatrix = Array(GRID_SIZE).fill(null).map(() => Array(GRID_SIZE).fill(null));
let cellElements = Array(GRID_SIZE).fill(null).map(() => Array(GRID_SIZE).fill(null));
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
let lastSnapTarget = null; // Stores the exact { row, col } shown by the live preview

// DOM Elements
const boardGrid = document.getElementById('boardGrid');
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
const btnSolve = document.getElementById('btnSolve');
const victoryModal = document.getElementById('victoryModal');
const victoryDesc = document.getElementById('victoryDesc');
const btnModalNext = document.getElementById('btnModalNext');

/**
 * Initialize 6x6 Grid Cells inside the Wooden Board
 */
function initBoardDOM() {
  boardGrid.innerHTML = '';
  for (let r = 0; r < GRID_SIZE; r++) {
    for (let c = 0; c < GRID_SIZE; c++) {
      const cell = document.createElement('div');
      cell.className = 'grid-cell';
      cell.dataset.row = r;
      cell.dataset.col = c;
      boardGrid.appendChild(cell);
      cellElements[r][c] = cell;
    }
  }
}

/**
 * CUSTOM RANDOMIZED REGION-GROWING ALGORITHM (BFS-INSPIRED)
 * Partitions the 6x6 board into N contiguous pieces with zero gaps.
 */
function generateBoardPartition(numPieces) {
  const grid = Array(GRID_SIZE).fill(null).map(() => Array(GRID_SIZE).fill(null));
  const seeds = [];

  // Step 1: Place N unique random seed cells
  while (seeds.length < numPieces) {
    const r = Math.floor(Math.random() * GRID_SIZE);
    const c = Math.floor(Math.random() * GRID_SIZE);
    if (!seeds.some(s => s.r === r && s.c === c)) {
      seeds.push({ r, c, id: seeds.length });
      grid[r][c] = seeds.length - 1;
    }
  }

  const queues = seeds.map(s => [{ r: s.r, c: s.c }]);
  let filledCount = numPieces;
  const totalCells = GRID_SIZE * GRID_SIZE;

  const directions = [
    { r: -1, c: 0 }, { r: 1, c: 0 },
    { r: 0, c: -1 }, { r: 0, c: 1 }
  ];

  // Step 2: Randomized Wavefront Expansion
  while (filledCount < totalCells) {
    let anyExpanded = false;
    for (let i = 0; i < numPieces; i++) {
      if (queues[i].length === 0) continue;

      const currIndex = Math.floor(Math.random() * queues[i].length);
      const curr = queues[i][currIndex];

      const validNeighbors = [];
      for (const d of directions) {
        const nr = curr.r + d.r;
        const nc = curr.c + d.c;
        if (nr >= 0 && nr < GRID_SIZE && nc >= 0 && nc < GRID_SIZE && grid[nr][nc] === null) {
          validNeighbors.push({ r: nr, c: nc });
        }
      }

      if (validNeighbors.length > 0) {
        const chosen = validNeighbors[Math.floor(Math.random() * validNeighbors.length)];
        grid[chosen.r][chosen.c] = i;
        queues[i].push(chosen);
        filledCount++;
        anyExpanded = true;
      } else {
        queues[i].splice(currIndex, 1);
      }
    }

    // Step 3: Orphan Cell Repair Pass
    if (!anyExpanded && filledCount < totalCells) {
      for (let r = 0; r < GRID_SIZE; r++) {
        for (let c = 0; c < GRID_SIZE; c++) {
          if (grid[r][c] === null) {
            for (const d of directions) {
              const nr = r + d.r;
              const nc = c + d.c;
              if (nr >= 0 && nr < GRID_SIZE && nc >= 0 && nc < GRID_SIZE && grid[nr][nc] !== null) {
                grid[r][c] = grid[nr][nc];
                filledCount++;
                break;
              }
            }
          }
        }
      }
    }
  }

  // Step 4: Normalize piece coordinates to local (0,0) origin
  const pieceShapes = Array(numPieces).fill(null).map(() => []);
  for (let r = 0; r < GRID_SIZE; r++) {
    for (let c = 0; c < GRID_SIZE; c++) {
      pieceShapes[grid[r][c]].push({ r, c });
    }
  }

  return pieceShapes.map((cells, idx) => {
    const minR = Math.min(...cells.map(c => c.r));
    const minC = Math.min(...cells.map(c => c.c));
    const normalizedCells = cells.map(c => ({ r: c.r - minR, c: c.c - minC }));
    return {
      id: idx,
      color: PALETTE[idx % PALETTE.length],
      cells: normalizedCells,
      targetR: minR,
      targetC: minC,
      width: Math.max(...normalizedCells.map(c => c.c)) + 1,
      height: Math.max(...normalizedCells.map(c => c.r)) + 1,
      homeDockIndex: idx % dockContainers.length
    };
  });
}

/**
 * Start (for Restart SEE restartGame FUNCTION) a Game Session
 */
function startNewGame() {
  gridMatrix = Array(GRID_SIZE).fill(null).map(() => Array(GRID_SIZE).fill(null));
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

// Restart a Game Session (ADDITION BY VASILIS)
function restartGame() {
  moveCount = 0;
  movesText.textContent = '0';
  resetTimer();

  // Reset board occupancy matrix and clear placed map / preview highlights
  gridMatrix = Array(GRID_SIZE).fill(null).map(() => Array(GRID_SIZE).fill(null));
  placedPiecesMap.clear();
  clearGridPreview();

  // Return every piece cleanly to its home perimeter dock with reset styles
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
 * Build a Wooden Animal Piece DOM Element (40px per cell)
 */
function createPieceElement(piece, isPlaced = false) {
  const pieceEl = document.createElement('div');
  pieceEl.className = `puzzle-piece ${isPlaced ? 'is-placed' : ''}`;
  pieceEl.dataset.pieceId = piece.id;

  pieceEl.style.width = `${piece.width * CELL_SIZE}px`;
  pieceEl.style.height = `${piece.height * CELL_SIZE}px`;

  piece.cells.forEach((cell, idx) => {
    const block = document.createElement('div');
    block.className = 'piece-block';
    block.style.width = `${CELL_SIZE - 2}px`;
    block.style.height = `${CELL_SIZE - 2}px`;
    block.style.left = `${cell.c * CELL_SIZE + 1}px`;
    block.style.top = `${cell.r * CELL_SIZE + 1}px`;
    block.style.backgroundColor = piece.color;

    if (idx === 0) {
      const face = document.createElement('div');
      face.className = 'face-features';
      face.innerHTML = '<div class="eye left"></div><div class="eye right"></div><div class="snout"></div>';
      block.appendChild(face);
    }

    pieceEl.appendChild(block);
  });

  pieceEl.addEventListener('pointerdown', onPointerDown);
  return pieceEl;
}

/**
 * Compute target (row, col) on the 240x240 boardGrid with edge tolerance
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
 * Live Grid Highlight Preview Helpers
 */
function clearGridPreview() {
  lastSnapTarget = null;
  for (let r = 0; r < GRID_SIZE; r++) {
    for (let c = 0; c < GRID_SIZE; c++) {
      cellElements[r][c].classList.remove('preview-valid', 'preview-invalid');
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
      cellElements[r][c].classList.add(highlightClass);
    }
  }
}

/**
 * POINTER DRAG & DROP HANDLERS (Window-level tracking, zero coordinate drift)
 */
function onPointerDown(e) {
  if (!isGameActive) return;
  e.preventDefault();

  const pieceEl = e.currentTarget;
  const pieceId = parseInt(pieceEl.dataset.pieceId, 10);
  activeDragPiece = pieces.find(p => p.id === pieceId);
  dragElement = pieceEl;

  const rect = pieceEl.getBoundingClientRect();
  grabOffsetX = e.clientX - rect.left;
  grabOffsetY = e.clientY - rect.top;

  // If lifted from the board, clear its occupied matrix cells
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

  // Use the exact target synchronized with the green live preview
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
 * Board Matrix Validation & Placement Helpers
 */
function canPlacePiece(piece, startRow, startCol) {
  for (const cell of piece.cells) {
    const r = startRow + cell.r;
    const c = startCol + cell.c;
    if (r < 0 || r >= GRID_SIZE || c < 0 || c >= GRID_SIZE) return false;
    if (gridMatrix[r][c] !== null) return false;
  }
  return true;
}

function placePieceOnBoard(element, piece, startRow, startCol) {
  for (const cell of piece.cells) {
    gridMatrix[startRow + cell.r][startCol + cell.c] = piece.id;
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
    gridMatrix[startRow + cell.r][startCol + cell.c] = null;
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

  gridMatrix = Array(GRID_SIZE).fill(null).map(() => Array(GRID_SIZE).fill(null));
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
btnModalRestart.addEventListener('click', () => {  victoryModal.classList.remove('active');   restartGame(); });
btnModalNext.addEventListener('click', () => {  victoryModal.classList.remove('active');   startNewGame(); });


// Boot Game
initBoardDOM();
startNewGame();