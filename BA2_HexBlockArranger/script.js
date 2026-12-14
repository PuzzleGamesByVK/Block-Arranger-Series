/**
 * HEX BLOCK ARRANGER - 3-COLUMN HONEYCOMB EDITION
 * Board Geometry: 17 rows tall; odd rows (1st, 3rd, ..., 17th -> 0-based even r) have 6 hex cells,
 * even rows (2nd, 4th, ..., 16th -> 0-based odd r) have 7 hex cells (110 cells total).
 * Uses Axial (q, r) coordinates for rigid, 1:1 synchronized hex translation & snapping.
 */
// THIS IS THE HEX VERSION
// CHECK OUT THE CLASSIC - SQUARE - DESKTOP READY - BLOCK ARRANGER

const NUM_ROWS = 17;
const ODD_ROW_COLS = 6;  // 1-based rows 1, 3, 5... (0-based even indices, indented +0.5 hexW)
const EVEN_ROW_COLS = 7; // 1-based rows 2, 4, 6... (0-based odd indices, aligned at x = 0)
const SQRT3 = Math.sqrt(3);
const SVG_NS = 'http://www.w3.org/2000/svg';

const PALETTE = [
  '#ef4444', '#f97316', '#f59e0b', '#10b981',
  '#3b82f6', '#5f7161', '#8b5cf6', '#ec4899',
  '#b3b142', '#812a5d', '#06b6d4', '#84cc16'
];

// Dynamic Hex Dimensions (scaled cleanly to fit viewport height)
let hexW = 36;
let hexH = hexW * (2 / SQRT3);
let stepY = hexH * 0.75;

// Game State (Default: 6 blocks)
let pieceCount = 6;
let gridMatrix = [];
let cellElements = [];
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
let lastSnapTarget = null; // Stores { r, c } shown by live preview

// DOM Elements
const boardGrid = document.getElementById('boardGrid');
const dockContainers = [
  document.getElementById('dockCol1'),
  document.getElementById('dockCol2')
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

/**
 * Row & Offset <-> Axial Coordinate Helpers (Pointy-Top Hex Grid)
 * Note: 0-based r = 0, 2, 4... are indented right by +0.5 hexW.
 */
function getColsInRow(r) {
  return (r % 2 === 0) ? ODD_ROW_COLS : EVEN_ROW_COLS;
}

function getTotalBoardCells() {
  return 9 * ODD_ROW_COLS + 8 * EVEN_ROW_COLS; // 54 + 56 = 110 hex cells
}

function isValidCell(r, c) {
  return r >= 0 && r < NUM_ROWS && c >= 0 && c < getColsInRow(r);
}

function offsetToAxial(r, c) {
  const q = c - Math.ceil(r / 2);
  return { q, r };
}

function axialToOffset(q, r) {
  const c = q + Math.ceil(r / 2);
  return { r, c };
}

function getHexPixelPos(r, c) {
  const indentX = (r % 2 === 0) ? (hexW / 2) : 0;
  return {
    x: c * hexW + indentX,
    y: r * stepY
  };
}

/**
 * Returns the 6 valid adjacent neighboring cells on the honeycomb board using axial directions
 */
function getHexNeighbors(r, c) {
  if (!isValidCell(r, c)) return [];
  const { q } = offsetToAxial(r, c);
  const axialDirs = [
    { dq: 1, dr: 0 },  { dq: -1, dr: 0 },
    { dq: 0, dr: -1 }, { dq: 1, dr: -1 },
    { dq: -1, dr: 1 }, { dq: 0, dr: 1 }
  ];

  const neighbors = [];
  for (const { dq, dr } of axialDirs) {
    const pos = axialToOffset(q + dq, r + dr);
    if (isValidCell(pos.r, pos.c)) {
      neighbors.push(pos);
    }
  }
  return neighbors;
}

/**
 * Compute responsive hex size so the 17-row board fits the desktop viewport without scroll
 */
function computeHexMetrics() {
  const availableH = Math.max(460, window.innerHeight - 112);
  const maxHexH = availableH / 13;
  hexW = Math.floor(maxHexH * (SQRT3 / 2));
  hexH = hexW * (2 / SQRT3);
  stepY = hexH * 0.75;
}

/**
 * Initialize 17-Row Honeycomb Board with Crisp SVG Hex Polygons
 */
function initBoardDOM() {
  computeHexMetrics();
  boardGrid.innerHTML = '';

  const boardPixelW = EVEN_ROW_COLS * hexW;
  const boardPixelH = (NUM_ROWS - 1) * stepY + hexH;
  boardGrid.style.width = `${boardPixelW}px`;
  boardGrid.style.height = `${boardPixelH}px`;

  const svg = document.createElementNS(SVG_NS, 'svg');
  svg.setAttribute('class', 'board-svg');
  svg.setAttribute('viewBox', `0 0 ${boardPixelW} ${boardPixelH}`);

  cellElements = [];
  for (let r = 0; r < NUM_ROWS; r++) {
    const cols = getColsInRow(r);
    const rowArr = [];
    for (let c = 0; c < cols; c++) {
      const { x, y } = getHexPixelPos(r, c);
      const pad = 0.75;
      const w = hexW - pad * 2;
      const h = hexH - pad * 2;
      const x0 = x + pad;
      const y0 = y + pad;

      const points = [
        `${x0 + w * 0.5},${y0}`,
        `${x0 + w},${y0 + h * 0.25}`,
        `${x0 + w},${y0 + h * 0.75}`,
        `${x0 + w * 0.5},${y0 + h}`,
        `${x0},${y0 + h * 0.75}`,
        `${x0},${y0 + h * 0.25}`
      ].join(' ');

      const poly = document.createElementNS(SVG_NS, 'polygon');
      poly.setAttribute('class', 'hex-cell-poly');
      poly.setAttribute('points', points);
      poly.dataset.row = r;
      poly.dataset.col = c;

      svg.appendChild(poly);
      rowArr.push(poly);
    }
    cellElements.push(rowArr);
  }

  boardGrid.appendChild(svg);
}

function createEmptyGridMatrix() {
  const matrix = [];
  for (let r = 0; r < NUM_ROWS; r++) {
    matrix.push(Array(getColsInRow(r)).fill(null));
  }
  return matrix;
}

/**
 * Checks whether all cells owned by `pieceId` form a single connected hex component
 */
function isPieceConnected(grid, pieceId) {
  const cells = [];
  for (let r = 0; r < NUM_ROWS; r++) {
    const cols = getColsInRow(r);
    for (let c = 0; c < cols; c++) {
      if (grid[r][c] === pieceId) {
        cells.push({ r, c });
      }
    }
  }

  if (cells.length <= 1) return true;

  const visited = new Set([`${cells[0].r},${cells[0].c}`]);
  const bfsQueue = [cells[0]];

  while (bfsQueue.length > 0) {
    const curr = bfsQueue.shift();
    for (const n of getHexNeighbors(curr.r, curr.c)) {
      const key = `${n.r},${n.c}`;
      if (!visited.has(key) && grid[n.r][n.c] === pieceId) {
        visited.add(key);
        bfsQueue.push(n);
      }
    }
  }

  return visited.size === cells.length;
}

/**
 * Error check & parallel repair on the generated partition:
 * 1. Re-attaches any cell with 0 same-piece neighbors to a valid neighbor (only if donor stays connected).
 * 2. Prevents oversized pieces from swallowing too many cells while keeping every piece 100% connected.
 */
function validateAndRepairPartition(grid, numPieces) {
  const totalCells = getTotalBoardCells();
  const targetSize = Math.ceil(totalCells / numPieces);
  const maxAllowedSize = Math.max(targetSize + 3, Math.ceil((totalCells / numPieces) * 1.25));

  for (let pass = 0; pass < 80; pass++) {
    let changed = false;

    // 1. Repair isolated/unconnected cells safely
    for (let r = 0; r < NUM_ROWS && !changed; r++) {
      const cols = getColsInRow(r);
      for (let c = 0; c < cols; c++) {
        const owner = grid[r][c];
        if (owner === null) continue;

        const neighbors = getHexNeighbors(r, c);
        const sameOwnerCount = neighbors.filter(n => grid[n.r][n.c] === owner).length;

        if (sameOwnerCount === 0) {
          const altNeighbor = neighbors.find(n => grid[n.r][n.c] !== null && grid[n.r][n.c] !== owner);
          if (altNeighbor) {
            const prevOwner = grid[r][c];
            grid[r][c] = grid[altNeighbor.r][altNeighbor.c];
            if (isPieceConnected(grid, prevOwner)) {
              changed = true;
              break;
            } else {
              grid[r][c] = prevOwner;
            }
          }
        }
      }
    }

    if (changed) continue;

    // 2. Count cells per piece
    const counts = Array(numPieces).fill(0);
    for (let r = 0; r < NUM_ROWS; r++) {
      for (let c = 0; c < getColsInRow(r); c++) {
        if (grid[r][c] !== null && grid[r][c] >= 0 && grid[r][c] < numPieces) {
          counts[grid[r][c]]++;
        }
      }
    }

    // 3. Reassign border leaf cells from oversized pieces to smaller adjacent pieces
    // ONLY when the donor piece remains 100% connected
    for (let r = 0; r < NUM_ROWS && !changed; r++) {
      const cols = getColsInRow(r);
      for (let c = 0; c < cols; c++) {
        const owner = grid[r][c];
        if (owner === null || counts[owner] <= maxAllowedSize) continue;

        const neighbors = getHexNeighbors(r, c);
        const candidateNeighbor = neighbors.find(n => {
          const nOwner = grid[n.r][n.c];
          return nOwner !== null && nOwner !== owner && counts[nOwner] < targetSize;
        });

        if (candidateNeighbor) {
          const prevOwner = grid[r][c];
          grid[r][c] = grid[candidateNeighbor.r][candidateNeighbor.c];
          if (isPieceConnected(grid, prevOwner)) {
            changed = true;
            break;
          } else {
            // Revert if transferring this cell would split the donor piece
            grid[r][c] = prevOwner;
          }
        }
      }
    }

    if (!changed) break;
  }
}

/**
 * RANDOMIZED HEX REGION-GROWING ALGORITHM (BFS-INSPIRED)
 * Partitions the 110-cell honeycomb board into N contiguous hex pieces with zero gaps.
 */
function generateBoardPartition(numPieces) {
  let grid = null;
  let allConnected = false;

  // Retry partition generation if any piece happens to end up disconnected (failsafe)
  for (let attempt = 0; attempt < 15 && !allConnected; attempt++) {
    grid = createEmptyGridMatrix();
    const seeds = [];
    const totalCells = getTotalBoardCells();
    const softCap = Math.max(4, Math.ceil((totalCells / numPieces) * 1.25));

    // Step 1: Place N unique random seed cells
    while (seeds.length < numPieces) {
      const r = Math.floor(Math.random() * NUM_ROWS);
      const c = Math.floor(Math.random() * getColsInRow(r));
      if (grid[r][c] === null) {
        const id = seeds.length;
        seeds.push({ r, c, id });
        grid[r][c] = id;
      }
    }

    const queues = seeds.map(s => [{ r: s.r, c: s.c }]);
    const sizes = Array(numPieces).fill(1);
    let filledCount = numPieces;

    // Step 2: Randomized Wavefront Expansion across 6 adjacent hex neighbors
    while (filledCount < totalCells) {
      let anyExpanded = false;

      for (let i = 0; i < numPieces; i++) {
        if (filledCount >= totalCells) break;
        if (queues[i].length === 0) continue;

        // Gently slow down pieces that already exceed softCap so all pieces stay balanced
        if (sizes[i] >= softCap && Math.random() < 0.75) {
          continue;
        }

        const currIndex = Math.floor(Math.random() * queues[i].length);
        const curr = queues[i][currIndex];

        if (!curr || !isValidCell(curr.r, curr.c)) {
          queues[i].splice(currIndex, 1);
          continue;
        }

        const validNeighbors = getHexNeighbors(curr.r, curr.c).filter(
          n => grid[n.r][n.c] === null
        );

        if (validNeighbors.length > 0) {
          const chosen = validNeighbors[Math.floor(Math.random() * validNeighbors.length)];
          grid[chosen.r][chosen.c] = i;
          queues[i].push(chosen);
          sizes[i]++;
          filledCount++;
          anyExpanded = true;
        } else {
          queues[i].splice(currIndex, 1);
        }
      }

      // Step 3: Strict Adjacent Repair Pass (keeps every piece 100% contiguous)
      if (!anyExpanded && filledCount < totalCells) {
        let repaired = false;
        for (let r = 0; r < NUM_ROWS && !repaired; r++) {
          const cols = getColsInRow(r);
          for (let c = 0; c < cols; c++) {
            if (grid[r][c] === null) {
              const occupiedNeighbor = getHexNeighbors(r, c).find(
                n => grid[n.r][n.c] !== null
              );
              if (occupiedNeighbor) {
                const ownerId = grid[occupiedNeighbor.r][occupiedNeighbor.c];
                grid[r][c] = ownerId;
                queues[ownerId].push({ r, c });
                sizes[ownerId]++;
                filledCount++;
                repaired = true;
                break;
              }
            }
          }
        }
      }
    }

    // Step 3b: Error check & parallel repair before building piece objects
    validateAndRepairPartition(grid, numPieces);

    // Verify 100% connectivity across all pieces
    allConnected = true;
    for (let pid = 0; pid < numPieces; pid++) {
      if (!isPieceConnected(grid, pid)) {
        allConnected = false;
        break;
      }
    }
  }

  // Step 4: Group cells by piece ID & store rigid axial deltas (dq, dr)
  const pieceShapes = Array(numPieces).fill(null).map(() => []);
  for (let r = 0; r < NUM_ROWS; r++) {
    const cols = getColsInRow(r);
    for (let c = 0; c < cols; c++) {
      const pid = grid[r][c];
      if (pid !== null && pid >= 0 && pid < numPieces) {
        pieceShapes[pid].push({ r, c });
      }
    }
  }

  return pieceShapes.map((cells, idx) => {
    const safeCells = cells.length > 0 ? cells : [{ r: 0, c: idx % ODD_ROW_COLS }];
    const anchor = safeCells[0];
    const anchorAxial = offsetToAxial(anchor.r, anchor.c);

    const pixelPositions = safeCells.map(cell => getHexPixelPos(cell.r, cell.c));
    const minX = Math.min(...pixelPositions.map(p => p.x));
    const minY = Math.min(...pixelPositions.map(p => p.y));
    const maxX = Math.max(...pixelPositions.map(p => p.x)) + hexW;
    const maxY = Math.max(...pixelPositions.map(p => p.y)) + hexH;

    const anchorPos = getHexPixelPos(anchor.r, anchor.c);

    const localCells = safeCells.map((cell, i) => {
      const cellAxial = offsetToAxial(cell.r, cell.c);
      return {
        dq: cellAxial.q - anchorAxial.q,
        dr: cellAxial.r - anchorAxial.r,
        localX: pixelPositions[i].x - minX,
        localY: pixelPositions[i].y - minY
      };
    });

    return {
      id: idx,
      color: PALETTE[idx % PALETTE.length],
      cells: localCells,
      anchorOffsetX: anchorPos.x - minX,
      anchorOffsetY: anchorPos.y - minY,
      targetR: anchor.r,
      targetC: anchor.c,
      pixelWidth: Math.max(hexW, maxX - minX),
      pixelHeight: Math.max(hexH, maxY - minY),
      homeDockIndex: idx % dockContainers.length
    };
  });
}

/**
 * Rigid Axial Translation: Maps every cell of a piece to exact (r, c) around target anchor
 * with zero shape distortion across odd/even rows.
 */
function getTranslatedCells(piece, anchorR, anchorC) {
  const anchorAxial = offsetToAxial(anchorR, anchorC);
  return piece.cells.map(cell => {
    return axialToOffset(anchorAxial.q + cell.dq, anchorAxial.r + cell.dr);
  });
}

/**
 * Start a New Game Session
 */
function startNewGame() {
  gridMatrix = createEmptyGridMatrix();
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

  gridMatrix = createEmptyGridMatrix();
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
 * Build a Wooden Hex Animal Piece DOM Element (1:1 scale with board hex cells)
 */
function createPieceElement(piece, isPlaced = false) {
  const pieceEl = document.createElement('div');
  pieceEl.className = `puzzle-piece ${isPlaced ? 'is-placed' : ''}`;
  pieceEl.dataset.pieceId = piece.id;

  pieceEl.style.width = `${piece.pixelWidth}px`;
  pieceEl.style.height = `${piece.pixelHeight}px`;

  piece.cells.forEach((cell, idx) => {
    const block = document.createElement('div');
    block.className = 'hex-block';
    block.style.width = `${hexW - 1.5}px`;
    block.style.height = `${hexH - 1.5}px`;
    block.style.left = `${cell.localX + 0.75}px`;
    block.style.top = `${cell.localY + 0.75}px`;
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
 * Compute nearest target anchor (r, c) on the 17-row honeycomb board
 * using exact anchor-hex center proximity.
 */
function computeSnapTarget(clientX, clientY, piece) {
  if (!piece) return null;
  const boardRect = boardGrid.getBoundingClientRect();
  const pieceLeft = clientX - grabOffsetX;
  const pieceTop = clientY - grabOffsetY;

  const anchorCenterX = (pieceLeft - boardRect.left) + piece.anchorOffsetX + hexW / 2;
  const anchorCenterY = (pieceTop - boardRect.top) + piece.anchorOffsetY + hexH / 2;

  let bestTarget = null;
  let minDistSq = Infinity;

  for (let r = 0; r < NUM_ROWS; r++) {
    const cols = getColsInRow(r);
    for (let c = 0; c < cols; c++) {
      const pos = getHexPixelPos(r, c);
      const cx = pos.x + hexW / 2;
      const cy = pos.y + hexH / 2;
      const dx = anchorCenterX - cx;
      const dy = anchorCenterY - cy;
      const distSq = dx * dx + dy * dy;

      if (distSq < minDistSq) {
        minDistSq = distSq;
        bestTarget = { r, c };
      }
    }
  }

  const maxSnapRadiusSq = (hexW * 1.2) * (hexW * 1.2);
  if (minDistSq > maxSnapRadiusSq) return null;

  return bestTarget;
}

/**
 * Live Hex Grid Highlight Preview Helpers
 */
function clearGridPreview() {
  lastSnapTarget = null;
  for (let r = 0; r < NUM_ROWS; r++) {
    const cols = getColsInRow(r);
    for (let c = 0; c < cols; c++) {
      if (cellElements[r] && cellElements[r][c]) {
        cellElements[r][c].classList.remove('preview-valid', 'preview-invalid');
      }
    }
  }
}

function updateGridPreview(clientX, clientY, piece) {
  clearGridPreview();
  const snap = computeSnapTarget(clientX, clientY, piece);
  if (!snap) return;

  lastSnapTarget = snap;
  const isValid = canPlacePiece(piece, snap.r, snap.c);
  const highlightClass = isValid ? 'preview-valid' : 'preview-invalid';
  const translated = getTranslatedCells(piece, snap.r, snap.c);

  for (const { r, c } of translated) {
    if (isValidCell(r, c) && cellElements[r] && cellElements[r][c]) {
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
  if (!activeDragPiece) return;

  dragElement = pieceEl;

  const rect = pieceEl.getBoundingClientRect();
  grabOffsetX = e.clientX - rect.left;
  grabOffsetY = e.clientY - rect.top;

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

  if (snap && canPlacePiece(activeDragPiece, snap.r, snap.c)) {
    placePieceOnBoard(dragElement, activeDragPiece, snap.r, snap.c);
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
function canPlacePiece(piece, anchorR, anchorC) {
  if (!piece) return false;
  const translated = getTranslatedCells(piece, anchorR, anchorC);
  for (const { r, c } of translated) {
    if (!isValidCell(r, c)) return false;
    if (gridMatrix[r][c] !== null) return false;
  }
  return true;
}

function placePieceOnBoard(element, piece, anchorR, anchorC) {
  const translated = getTranslatedCells(piece, anchorR, anchorC);
  for (const { r, c } of translated) {
    gridMatrix[r][c] = piece.id;
  }

  placedPiecesMap.set(piece.id, { r: anchorR, c: anchorC });

  const anchorPos = getHexPixelPos(anchorR, anchorC);
  element.classList.add('is-placed');
  element.style.position = 'absolute';
  element.style.left = `${anchorPos.x - piece.anchorOffsetX}px`;
  element.style.top = `${anchorPos.y - piece.anchorOffsetY}px`;
  boardGrid.appendChild(element);
}

function clearPieceFromMatrix(piece, anchorR, anchorC) {
  const translated = getTranslatedCells(piece, anchorR, anchorC);
  for (const { r, c } of translated) {
    if (isValidCell(r, c)) {
      gridMatrix[r][c] = null;
    }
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

  gridMatrix = createEmptyGridMatrix();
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

/**
 * Final runtime consistency check & repair helper
 */
function runFinalStateCheck() {
  if (!Array.isArray(gridMatrix) || gridMatrix.length !== NUM_ROWS) {
    gridMatrix = createEmptyGridMatrix();
  }
  if (!Array.isArray(pieces) || pieces.length !== pieceCount) {
    startNewGame();
  }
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
runFinalStateCheck();