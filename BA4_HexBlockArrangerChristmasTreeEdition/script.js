/**
 * HEX BLOCK ARRANGER - CHRISTMAS TREE EDITION (ETHGCT + BETHLEHEM STAR)
 * - 9 rows of hexagons (r in 1..9):
 *   r=1 -> c in [0] (1 hex)
 *   r=2 -> c in [-5, 5] (2 hexes)
 *   r=3 -> c in [-10, 0, 10] (3 hexes)
 *   ...
 *   r=9 -> c in [-40, -30, -20, -10, 0, 10, 20, 30, 40] (9 hexes)
 *   Total: 45 hexagons x 6 clockwise triangles (sub = 1..6) = 270 triangles.
 * - GRAPHIC_SCALE = 1 and DOCK_PIECE_SCALE = 1 with minimal top/bottom padding
 *   and 2 Inventory Docking Boards (Left & Right).
 */

const ROW_START = 1;
const ROW_END = 9;
const TOTAL_HEXES = 45;
const TOTAL_TRIANGLES = 270;
const SQRT3 = Math.sqrt(3);
const GRAPHIC_SCALE = 1;
const DOCK_PIECE_SCALE = 1;
const SVG_NS = 'http://www.w3.org/2000/svg';

// 12 Christmas Tree Foliage Greens
const TREE_PALETTE = [
  '#011f14', '#013220', '#01452c', '#025839',
  '#026c45', '#037f51', '#6fcd3d', '#205d26',
  '#a1d044', '#0b3b16', '#037314', '#85a642'
];

// 12 Matching Warm Christmas Bauble Colors
const BAUBLE_PALETTE = [
  '#f9c36c', '#FAB700', '#F6D12C', '#D63C24',
  '#FF6D1F', '#A42D35', '#FF8B3D', '#FF691F',
  '#FFB85C', '#FFDB80', '#FFEBAD', '#f9e7a4'
];

// Dynamic Hex Dimensions with tight top/bottom margins
let hexW = 34;
let hexH = 42;
let stepY = hexH * 0.75;
let starApexPos = { x: 170, y: 18 };
let boardPixelW = 340;
let boardPixelH = 380;

// Game State
let pieceCount = 6;
let validTriKeys = [];
let validTriSet = new Set();
let cellGrid = new Map();
let triPolyMap = new Map();
let triGeomMap = new Map();
let hexCenterMap = new Map();
let pieces = [];
let placedPiecesMap = new Map();
let moveCount = 0;
let timerInterval = null;
let secondsElapsed = 0;
let isGameActive = false;
let starFlyTimeout = null;

// Drag & Drop State
let activeDragPiece = null;
let dragElement = null;
let grabOffsetX = 0;
let grabOffsetY = 0;
let lastSnapTarget = null;

// DOM Elements
const boardGrid = document.getElementById('boardGrid');
const playerNameInput = document.getElementById('playerNameInput');
const pieceCountSelect = document.getElementById('pieceCountSelect');
const timerText = document.getElementById('timerText');
const movesText = document.getElementById('movesText');
const btnNewGame = document.getElementById('btnNewGame');
const btnRestartGame = document.getElementById('btnRestartGame');
const btnSolve = document.getElementById('btnSolve');
const bethlehemStarFlyer = document.getElementById('bethlehemStarFlyer');

const leftIdbColumn = document.getElementById('leftIdbColumn');
const rightIdbColumn = document.getElementById('rightIdbColumn');
const leftSceOverlay = document.getElementById('leftSceOverlay');
const rightSceOverlay = document.getElementById('rightSceOverlay');
const dockContainers = [
  document.getElementById('dockCol1'),
  document.getElementById('dockCol2')
];

/**
 * ============================================================================
 * INDEXING & COORDINATE SYSTEM (r in 1..9, symmetric c, clockwise sub 1..6)
 * ============================================================================
 */

function makeTriKey(r, c, sub) {
  return `${r},${c},${sub}`;
}

function makeHexKey(r, c) {
  return `${r},${c}`;
}

function getColsForRow(r) {
  if (r < ROW_START || r > ROW_END) return [];
  const cols = [];
  const startC = -5 * (r - 1);
  for (let i = 0; i < r; i++) {
    cols.push(startC + i * 10);
  }
  return cols;
}

function isValidHex(r, c) {
  if (r < ROW_START || r > ROW_END) return false;
  return getColsForRow(r).includes(c);
}

function isValidTriangle(r, c, sub) {
  return sub >= 1 && sub <= 6 && isValidHex(r, c);
}

function getTriangleNeighbors(r, c, sub) {
  if (!isValidTriangle(r, c, sub)) return [];

  const neighbors = [];
  const prevSub = sub === 1 ? 6 : sub - 1;
  const nextSub = sub === 6 ? 1 : sub + 1;
  neighbors.push({ r, c, sub: prevSub });
  neighbors.push({ r, c, sub: nextSub });

  let adjHex = null;
  let adjSub = null;

  switch (sub) {
    case 1:
      adjHex = { r: r - 1, c: c + 5 };
      adjSub = 4;
      break;
    case 2:
      adjHex = { r: r, c: c + 10 };
      adjSub = 5;
      break;
    case 3:
      adjHex = { r: r + 1, c: c + 5 };
      adjSub = 6;
      break;
    case 4:
      adjHex = { r: r + 1, c: c - 5 };
      adjSub = 1;
      break;
    case 5:
      adjHex = { r: r, c: c - 10 };
      adjSub = 2;
      break;
    case 6:
      adjHex = { r: r - 1, c: c - 5 };
      adjSub = 3;
      break;
  }

  if (adjHex && isValidTriangle(adjHex.r, adjHex.c, adjSub)) {
    neighbors.push({ r: adjHex.r, c: adjHex.c, sub: adjSub });
  }

  return neighbors;
}

function getTranslatedTriangles(piece, anchorR, anchorC, anchorSub) {
  const baseCell = piece.cells[0];
  if (anchorSub !== baseCell.sub) return null;

  const shiftR = anchorR - baseCell.r;
  const shiftC = anchorC - baseCell.c;

  return piece.cells.map(cell => ({
    r: cell.r + shiftR,
    c: cell.c + shiftC,
    sub: cell.sub
  }));
}

/**
 * ============================================================================
 * RESPONSIVE METRICS (SCALE = 1, TIGHT TOP/BOTTOM GAPS) & ETHGCT SVG BOARD
 * ============================================================================
 */

function computeBoardMetrics() {
  const availableH = Math.max(320, window.innerHeight - 108);
  const starTopPad = Math.max(16, Math.round(availableH * 0.055));
  const bottomPad = 2;
  const treeAvailableH = availableH - starTopPad - bottomPad;

  const baseHexH = Math.floor(treeAvailableH / 7.0);
  const baseHexW = Math.floor((baseHexH * (SQRT3 / 2)) / 1.12);

  hexH = Math.max(20, Math.floor(baseHexH * GRAPHIC_SCALE));
  hexW = Math.max(17, Math.floor(baseHexW * GRAPHIC_SCALE));
  stepY = hexH * 0.75;

  boardPixelW = 9 * hexW + 10;
  boardPixelH = starTopPad + 8 * stepY + hexH + bottomPad;
  starApexPos = {
    x: boardPixelW / 2,
    y: starTopPad * 0.5
  };
}

function getHexCenterPixel(r, c) {
  const centerX = boardPixelW / 2;
  const starTopPad = Math.max(16, Math.round((Math.max(320, window.innerHeight - 108)) * 0.055));
  const topY = starTopPad + hexH / 2;
  const cx = centerX + (c / 10) * hexW;
  const cy = topY + (r - ROW_START) * stepY;
  return { cx, cy };
}

function getHexVertices(cx, cy, w, h) {
  const hw = w / 2;
  const hh = h / 2;
  const qh = h / 4;
  return [
    { x: cx,      y: cy - hh },
    { x: cx + hw, y: cy - qh },
    { x: cx + hw, y: cy + qh },
    { x: cx,      y: cy + hh },
    { x: cx - hw, y: cy + qh },
    { x: cx - hw, y: cy - qh }
  ];
}

function buildStarPolygonPoints(cx, cy, outerR, innerR, pointsCount = 5) {
  const coords = [];
  const step = Math.PI / pointsCount;
  for (let i = 0; i < pointsCount * 2; i++) {
    const r = i % 2 === 0 ? outerR : innerR;
    const angle = -Math.PI / 2 + i * step;
    const x = cx + Math.cos(angle) * r;
    const y = cy + Math.sin(angle) * r;
    coords.push(`${x.toFixed(2)},${y.toFixed(2)}`);
  }
  return coords.join(' ');
}

function initBoardDOM() {
  computeBoardMetrics();
  boardGrid.innerHTML = '';
  validTriKeys = [];
  validTriSet.clear();
  triPolyMap.clear();
  triGeomMap.clear();
  hexCenterMap.clear();

  boardGrid.style.width = `${boardPixelW}px`;
  boardGrid.style.height = `${boardPixelH}px`;

  const svg = document.createElementNS(SVG_NS, 'svg');
  svg.setAttribute('class', 'board-svg');
  svg.setAttribute('viewBox', `0 0 ${boardPixelW} ${boardPixelH}`);

  const defs = document.createElementNS(SVG_NS, 'defs');
  defs.innerHTML = `
    <filter id="baubleBokehFilter" x="-80%" y="-80%" width="260%" height="260%">
      <feGaussianBlur in="SourceGraphic" stdDeviation="1.9" result="blur1" />
      <feGaussianBlur in="SourceGraphic" stdDeviation="3.8" result="blur2" />
      <feMerge>
        <feMergeNode in="blur2" />
        <feMergeNode in="blur1" />
        <feMergeNode in="SourceGraphic" />
      </feMerge>
    </filter>
    <filter id="starGoldGlowFilter" x="-90%" y="-90%" width="280%" height="280%">
      <feGaussianBlur in="SourceGraphic" stdDeviation="2.5" result="starBlur1" />
      <feGaussianBlur in="SourceGraphic" stdDeviation="5.5" result="starBlur2" />
      <feMerge>
        <feMergeNode in="starBlur2" />
        <feMergeNode in="starBlur1" />
        <feMergeNode in="SourceGraphic" />
      </feMerge>
    </filter>
    <radialGradient id="settledGoldGrad" cx="45%" cy="38%" r="62%">
      <stop offset="0%" stop-color="#FFF9C4" />
      <stop offset="55%" stop-color="#F6D12C" />
      <stop offset="100%" stop-color="#D97706" />
    </radialGradient>
  `;
  svg.appendChild(defs);

  const starOuterR = Math.max(9, hexH * 0.36);
  const starInnerR = starOuterR * 0.43;
  const starPoints = buildStarPolygonPoints(starApexPos.x, starApexPos.y, starOuterR, starInnerR, 5);

  const starPlaceholder = document.createElementNS(SVG_NS, 'polygon');
  starPlaceholder.setAttribute('class', 'bethlehem-star-placeholder');
  starPlaceholder.setAttribute('points', starPoints);
  svg.appendChild(starPlaceholder);

  const starSettled = document.createElementNS(SVG_NS, 'polygon');
  starSettled.setAttribute('class', 'bethlehem-star-settled');
  starSettled.setAttribute('points', starPoints);
  svg.appendChild(starSettled);

  const triLayer = document.createElementNS(SVG_NS, 'g');
  const hexOutlineLayer = document.createElementNS(SVG_NS, 'g');

  for (let r = ROW_START; r <= ROW_END; r++) {
    const cols = getColsForRow(r);
    for (const c of cols) {
      const { cx, cy } = getHexCenterPixel(r, c);
      hexCenterMap.set(makeHexKey(r, c), { cx, cy });

      const verts = getHexVertices(cx, cy, hexW, hexH);

      for (let sub = 1; sub <= 6; sub++) {
        const vA = verts[sub - 1];
        const vB = verts[sub % 6];
        const pCenter = { x: cx, y: cy };

        const centroid = {
          x: (pCenter.x + vA.x + vB.x) / 3,
          y: (pCenter.y + vA.y + vB.y) / 3
        };

        const key = makeTriKey(r, c, sub);
        validTriKeys.push(key);
        validTriSet.add(key);
        triGeomMap.set(key, {
          r, c, sub,
          vertices: [pCenter, vA, vB],
          centroid,
          hexCenter: { cx, cy }
        });

        const poly = document.createElementNS(SVG_NS, 'polygon');
        poly.setAttribute('class', 'tri-cell-poly');
        poly.setAttribute(
          'points',
          `${pCenter.x.toFixed(2)},${pCenter.y.toFixed(2)} ${vA.x.toFixed(2)},${vA.y.toFixed(2)} ${vB.x.toFixed(2)},${vB.y.toFixed(2)}`
        );
        poly.dataset.r = r;
        poly.dataset.c = c;
        poly.dataset.sub = sub;

        triLayer.appendChild(poly);
        triPolyMap.set(key, poly);
      }

      const hexPoly = document.createElementNS(SVG_NS, 'polygon');
      hexPoly.setAttribute('class', 'hex-outline-poly');
      hexPoly.setAttribute(
        'points',
        verts.map(v => `${v.x.toFixed(2)},${v.y.toFixed(2)}`).join(' ')
      );
      hexOutlineLayer.appendChild(hexPoly);
    }
  }

  svg.appendChild(triLayer);
  svg.appendChild(hexOutlineLayer);
  boardGrid.appendChild(svg);

  const fxOverlay = buildSceOverlaySVG();
  boardGrid.appendChild(fxOverlay);
}

function buildSceOverlaySVG() {
  const fxSvg = document.createElementNS(SVG_NS, 'svg');
  fxSvg.setAttribute('class', 'board-fx-overlay');
  fxSvg.setAttribute('viewBox', `0 0 ${boardPixelW} ${boardPixelH}`);

  const snowGroup = document.createElementNS(SVG_NS, 'g');
  let hexIdx = 0;
  for (const [, { cx, cy }] of hexCenterMap.entries()) {
    const rMain = Math.min(hexW, hexH) * 0.24;
    const rBranch = rMain * 0.42;
    const snowPathParts = [];

    for (let k = 0; k < 6; k++) {
      const angle = (Math.PI / 6) + (k * Math.PI) / 3;
      const cosA = Math.cos(angle);
      const sinA = Math.sin(angle);
      const tipX = cx + rMain * cosA;
      const tipY = cy + rMain * sinA;
      snowPathParts.push(`M ${cx.toFixed(1)} ${cy.toFixed(1)} L ${tipX.toFixed(1)} ${tipY.toFixed(1)}`);

      const midX = cx + rMain * 0.62 * cosA;
      const midY = cy + rMain * 0.62 * sinA;
      const leftTickX = midX + rBranch * Math.cos(angle - 0.65);
      const leftTickY = midY + rBranch * Math.sin(angle - 0.65);
      const rightTickX = midX + rBranch * Math.cos(angle + 0.65);
      const rightTickY = midY + rBranch * Math.sin(angle + 0.65);

      snowPathParts.push(`M ${leftTickX.toFixed(1)} ${leftTickY.toFixed(1)} L ${midX.toFixed(1)} ${midY.toFixed(1)} L ${rightTickX.toFixed(1)} ${rightTickY.toFixed(1)}`);
    }

    const flake = document.createElementNS(SVG_NS, 'path');
    flake.setAttribute('class', 'hex-snowflake');
    flake.setAttribute('d', snowPathParts.join(' '));

    const dur = (2.6 + ((hexIdx * 7) % 13) * 0.16).toFixed(2);
    const delay = (-((hexIdx * 5) % 17) * 0.24).toFixed(2);
    flake.style.setProperty('--s-dur', `${dur}s`);
    flake.style.setProperty('--s-delay', `${delay}s`);

    snowGroup.appendChild(flake);
    hexIdx++;
  }
  fxSvg.appendChild(snowGroup);

  const ribbonGroup = document.createElementNS(SVG_NS, 'g');
  const centerX = boardPixelW / 2;
  const topY = Math.max(16, Math.round(hexH * 0.72));
  const bottomY = boardPixelH - 4;
  const totalHeight = bottomY - topY;
  const turns = 4.25;
  const samples = 180;

  let frontPathD = '';
  let backPathD = '';
  let wasFront = null;

  for (let i = 0; i <= samples; i++) {
    const t = i / samples;
    const y = topY + t * totalHeight;
    const halfSpan = hexW * (0.95 + t * 3.75);
    const theta = t * turns * Math.PI * 2;
    const x = centerX + Math.cos(theta) * halfSpan;
    const yTilted = y + Math.sin(theta) * (hexH * 0.16);
    const isFront = Math.sin(theta) >= 0;

    if (isFront) {
      frontPathD += (wasFront === true ? ' L ' : ' M ') + `${x.toFixed(1)} ${yTilted.toFixed(1)}`;
    } else {
      backPathD += (wasFront === false ? ' L ' : ' M ') + `${x.toFixed(1)} ${yTilted.toFixed(1)}`;
    }
    wasFront = isFront;
  }

  const strokeW = Math.max(3.2, hexW * 0.115);
  const dashOn = Math.round(strokeW * 3.8);
  const dashOff = Math.round(strokeW * 2.4);

  const backRibbon = document.createElementNS(SVG_NS, 'path');
  backRibbon.setAttribute('class', 'helical-ribbon-back');
  backRibbon.setAttribute('d', backPathD);
  backRibbon.setAttribute('stroke-width', strokeW.toFixed(1));

  const frontRibbon = document.createElementNS(SVG_NS, 'path');
  frontRibbon.setAttribute('class', 'helical-ribbon-front');
  frontRibbon.setAttribute('d', frontPathD);
  frontRibbon.setAttribute('stroke-width', strokeW.toFixed(1));
  frontRibbon.setAttribute('stroke-dasharray', `${dashOn} ${dashOff}`);
  frontRibbon.style.setProperty('--ribbon-dash-period', `${dashOn + dashOff}`);

  ribbonGroup.appendChild(backRibbon);
  ribbonGroup.appendChild(frontRibbon);
  fxSvg.appendChild(ribbonGroup);

  return fxSvg;
}

/**
 * ============================================================================
 * SAFE BOUNDED TRIANGLE PARTITION GENERATOR (270 TRIANGLES -> N PIECES)
 * ============================================================================
 */

function createEmptyCellGrid() {
  const map = new Map();
  for (let i = 0; i < validTriKeys.length; i++) {
    map.set(validTriKeys[i], null);
  }
  return map;
}

function parseTriKey(key) {
  const parts = key.split(',');
  return {
    r: Number(parts[0]),
    c: Number(parts[1]),
    sub: Number(parts[2])
  };
}

function generateSinglePartitionAttempt(numPieces) {
  const gridMap = createEmptyCellGrid();
  const softCap = Math.max(8, Math.ceil((TOTAL_TRIANGLES / numPieces) * 1.25));

  const chosenIndices = new Set();
  const queues = Array.from({ length: numPieces }, () => []);
  const sizes = Array(numPieces).fill(0);

  let seedGuard = 0;
  while (chosenIndices.size < numPieces && seedGuard < 500) {
    seedGuard++;
    const randIdx = Math.floor(Math.random() * validTriKeys.length);
    if (!chosenIndices.has(randIdx)) {
      const pid = chosenIndices.size;
      chosenIndices.add(randIdx);
      const key = validTriKeys[randIdx];
      gridMap.set(key, pid);
      queues[pid].push(parseTriKey(key));
      sizes[pid] = 1;
    }
  }

  let filledCount = numPieces;
  let stepGuard = 0;
  const maxSteps = TOTAL_TRIANGLES * 12;

  while (filledCount < TOTAL_TRIANGLES && stepGuard < maxSteps) {
    stepGuard++;
    let anyExpanded = false;

    for (let pid = 0; pid < numPieces; pid++) {
      if (filledCount >= TOTAL_TRIANGLES) break;
      if (queues[pid].length === 0) continue;

      if (sizes[pid] >= softCap && Math.random() < 0.72) {
        continue;
      }

      const qIdx = Math.floor(Math.random() * queues[pid].length);
      const curr = queues[pid][qIdx];
      const neighbors = getTriangleNeighbors(curr.r, curr.c, curr.sub);
      const openNeighbors = [];

      for (let i = 0; i < neighbors.length; i++) {
        const nKey = makeTriKey(neighbors[i].r, neighbors[i].c, neighbors[i].sub);
        if (gridMap.get(nKey) === null) {
          openNeighbors.push(neighbors[i]);
        }
      }

      if (openNeighbors.length > 0) {
        const next = openNeighbors[Math.floor(Math.random() * openNeighbors.length)];
        const nextKey = makeTriKey(next.r, next.c, next.sub);
        gridMap.set(nextKey, pid);
        queues[pid].push(next);
        sizes[pid]++;
        filledCount++;
        anyExpanded = true;
      } else {
        queues[pid].splice(qIdx, 1);
      }
    }

    if (!anyExpanded && filledCount < TOTAL_TRIANGLES) {
      for (let i = 0; i < validTriKeys.length; i++) {
        const key = validTriKeys[i];
        if (gridMap.get(key) === null) {
          const { r, c, sub } = parseTriKey(key);
          const neighbors = getTriangleNeighbors(r, c, sub);
          for (let j = 0; j < neighbors.length; j++) {
            const nKey = makeTriKey(neighbors[j].r, neighbors[j].c, neighbors[j].sub);
            const ownerId = gridMap.get(nKey);
            if (ownerId !== null && ownerId !== undefined) {
              gridMap.set(key, ownerId);
              queues[ownerId].push({ r, c, sub });
              sizes[ownerId]++;
              filledCount++;
              break;
            }
          }
          break;
        }
      }
    }
  }

  for (let i = 0; i < validTriKeys.length; i++) {
    const key = validTriKeys[i];
    if (gridMap.get(key) === null || gridMap.get(key) === undefined) {
      const { r, c, sub } = parseTriKey(key);
      const neighbors = getTriangleNeighbors(r, c, sub);
      let assigned = false;
      for (let j = 0; j < neighbors.length; j++) {
        const nKey = makeTriKey(neighbors[j].r, neighbors[j].c, neighbors[j].sub);
        const ownerId = gridMap.get(nKey);
        if (typeof ownerId === 'number') {
          gridMap.set(key, ownerId);
          assigned = true;
          break;
        }
      }
      if (!assigned) {
        gridMap.set(key, i % numPieces);
      }
    }
  }

  return gridMap;
}

function generateBoardPartition(numPieces) {
  const gridMap = generateSinglePartitionAttempt(numPieces);

  const pieceCellsRaw = Array.from({ length: numPieces }, () => []);
  for (let i = 0; i < validTriKeys.length; i++) {
    const key = validTriKeys[i];
    const pid = gridMap.get(key);
    const safePid = (typeof pid === 'number' && pid >= 0 && pid < numPieces) ? pid : (i % numPieces);
    pieceCellsRaw[safePid].push(parseTriKey(key));
  }

  const builtPieces = pieceCellsRaw.map((cells, idx) => {
    const safeCells = cells.length > 0 ? cells : [parseTriKey(validTriKeys[idx % validTriKeys.length])];
    const orderedCells = orderCellsByTraversal(safeCells);
    const anchor = orderedCells[0];

    let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
    for (let i = 0; i < orderedCells.length; i++) {
      const cell = orderedCells[i];
      const geom = triGeomMap.get(makeTriKey(cell.r, cell.c, cell.sub));
      for (let vIdx = 0; vIdx < geom.vertices.length; vIdx++) {
        const v = geom.vertices[vIdx];
        if (v.x < minX) minX = v.x;
        if (v.y < minY) minY = v.y;
        if (v.x > maxX) maxX = v.x;
        if (v.y > maxY) maxY = v.y;
      }
    }

    const localCells = orderedCells.map((cell, scanIdx) => {
      const geom = triGeomMap.get(makeTriKey(cell.r, cell.c, cell.sub));
      return {
        r: cell.r,
        c: cell.c,
        sub: cell.sub,
        hasBauble: scanIdx % 2 === 1,
        localVertices: geom.vertices.map(v => ({
          x: v.x - minX,
          y: v.y - minY
        })),
        localCentroid: {
          x: geom.centroid.x - minX,
          y: geom.centroid.y - minY
        }
      };
    });

    return {
      id: idx,
      color: TREE_PALETTE[idx % TREE_PALETTE.length],
      baubleColor: BAUBLE_PALETTE[idx % BAUBLE_PALETTE.length],
      cells: localCells,
      targetAnchor: { r: anchor.r, c: anchor.c, sub: anchor.sub },
      pixelWidth: Math.max(12, maxX - minX),
      pixelHeight: Math.max(12, maxY - minY),
      homeDockIndex: idx % dockContainers.length
    };
  });

  // Sort widest pieces first so wide pieces sit near the top of the 2 IDBs
  const sortedByWidth = [...builtPieces].sort((a, b) => b.pixelWidth - a.pixelWidth);
  sortedByWidth.forEach((p, rank) => {
    p.homeDockIndex = rank % dockContainers.length;
  });

  return sortedByWidth;
}

function orderCellsByTraversal(cells) {
  if (cells.length <= 1) return cells;
  const cellSet = new Set(cells.map(c => makeTriKey(c.r, c.c, c.sub)));
  const visited = new Set();
  const result = [];

  for (let s = 0; s < cells.length; s++) {
    const start = cells[s];
    const startKey = makeTriKey(start.r, start.c, start.sub);
    if (visited.has(startKey)) continue;

    visited.add(startKey);
    const queue = [start];
    let head = 0;

    while (head < queue.length) {
      const curr = queue[head++];
      result.push(curr);

      const neighbors = getTriangleNeighbors(curr.r, curr.c, curr.sub);
      for (let i = 0; i < neighbors.length; i++) {
        const n = neighbors[i];
        const nKey = makeTriKey(n.r, n.c, n.sub);
        if (cellSet.has(nKey) && !visited.has(nKey)) {
          visited.add(nKey);
          queue.push(n);
        }
      }
    }
  }

  return result;
}

/**
 * ============================================================================
 * SVG PIECE CONSTRUCTION (CHRISTMAS TREE FOLIAGE + BAUBLE ORNAMENTS)
 * ============================================================================
 */

function createPieceElement(piece, isPlaced = false) {
  const pieceEl = document.createElement('div');
  pieceEl.className = `puzzle-piece ${isPlaced ? 'is-placed' : ''}`;
  pieceEl.dataset.pieceId = piece.id;
  pieceEl.style.width = `${piece.pixelWidth}px`;
  pieceEl.style.height = `${piece.pixelHeight}px`;

  const svg = document.createElementNS(SVG_NS, 'svg');
  svg.setAttribute('class', 'piece-svg');
  svg.setAttribute('viewBox', `0 0 ${piece.pixelWidth} ${piece.pixelHeight}`);

  const triGroup = document.createElementNS(SVG_NS, 'g');
  const baubleGroup = document.createElementNS(SVG_NS, 'g');
  const baubleRadius = Math.max(2, Math.min(hexW, hexH) * 0.115);

  piece.cells.forEach((cell, cellIdx) => {
    const pts = cell.localVertices
      .map(v => `${v.x.toFixed(2)},${v.y.toFixed(2)}`)
      .join(' ');

    const poly = document.createElementNS(SVG_NS, 'polygon');
    poly.setAttribute('points', pts);
    poly.setAttribute('fill', piece.color);
    poly.setAttribute('stroke', 'rgba(255, 255, 255, 0.22)');
    poly.setAttribute('stroke-width', '0.75');
    poly.setAttribute('stroke-linejoin', 'round');
    triGroup.appendChild(poly);

    if (cell.hasBauble) {
      const orb = document.createElementNS(SVG_NS, 'circle');
      orb.setAttribute('class', 'bauble-orb');
      orb.setAttribute('cx', cell.localCentroid.x.toFixed(2));
      orb.setAttribute('cy', cell.localCentroid.y.toFixed(2));
      orb.setAttribute('r', baubleRadius.toFixed(2));
      orb.setAttribute('fill', piece.baubleColor);
      orb.setAttribute('stroke', 'rgba(255, 255, 255, 0.65)');
      orb.setAttribute('stroke-width', '0.55');

      const dur = (2.4 + ((piece.id * 5 + cellIdx * 3) % 11) * 0.18).toFixed(2);
      const delay = (-((piece.id * 3 + cellIdx * 7) % 13) * 0.22).toFixed(2);
      orb.style.setProperty('--b-dur', `${dur}s`);
      orb.style.setProperty('--b-delay', `${delay}s`);

      baubleGroup.appendChild(orb);
    }
  });

  svg.appendChild(triGroup);
  svg.appendChild(baubleGroup);
  pieceEl.appendChild(svg);

  pieceEl.addEventListener('pointerdown', onPointerDown);
  return pieceEl;
}

/**
 * ============================================================================
 * GAME LIFECYCLE, BETHLEHEM STAR FLY-IN & STAGE CLEAR EVENT (SCE)
 * ============================================================================
 */

function resetStarFlyer() {
  if (starFlyTimeout) {
    clearTimeout(starFlyTimeout);
    starFlyTimeout = null;
  }
  bethlehemStarFlyer.classList.remove('is-flying');
  bethlehemStarFlyer.style.opacity = '';
  bethlehemStarFlyer.style.left = '';
  bethlehemStarFlyer.style.top = '';
  bethlehemStarFlyer.style.width = '';
  bethlehemStarFlyer.style.height = '';
  bethlehemStarFlyer.style.marginLeft = '';
  bethlehemStarFlyer.style.marginTop = '';
  bethlehemStarFlyer.style.transform = '';
}

function launchBethlehemStarFlyIn() {
  resetStarFlyer();

  const boardRect = boardGrid.getBoundingClientRect();
  const targetX = boardRect.left + starApexPos.x;
  const targetY = boardRect.top + starApexPos.y;
  const targetSize = Math.max(20, Math.round(hexH * 0.76));

  const startSize = Math.min(window.innerWidth * 0.5, window.innerHeight * 0.5, 340);
  bethlehemStarFlyer.style.left = '50%';
  bethlehemStarFlyer.style.top = '50%';
  bethlehemStarFlyer.style.width = `${startSize}px`;
  bethlehemStarFlyer.style.height = `${startSize}px`;
  bethlehemStarFlyer.style.marginLeft = `${-startSize / 2}px`;
  bethlehemStarFlyer.style.marginTop = `${-startSize / 2}px`;
  bethlehemStarFlyer.style.transform = 'scale(1) rotate(180deg)';
  bethlehemStarFlyer.style.opacity = '1';

  void bethlehemStarFlyer.offsetWidth;

  bethlehemStarFlyer.classList.add('is-flying');
  bethlehemStarFlyer.style.left = `${targetX}px`;
  bethlehemStarFlyer.style.top = `${targetY}px`;
  bethlehemStarFlyer.style.width = `${targetSize}px`;
  bethlehemStarFlyer.style.height = `${targetSize}px`;
  bethlehemStarFlyer.style.marginLeft = `${-targetSize / 2}px`;
  bethlehemStarFlyer.style.marginTop = `${-targetSize / 2}px`;
  bethlehemStarFlyer.style.transform = 'scale(1) rotate(360deg)';

  starFlyTimeout = setTimeout(() => {
    boardGrid.classList.add('sce-star-allowed');
    bethlehemStarFlyer.classList.remove('is-flying');
    bethlehemStarFlyer.style.opacity = '0';
  }, 1060);
}

function clearSceState() {
  resetStarFlyer();
  boardGrid.classList.remove('sce-triggered', 'sce-ribbon-allowed', 'sce-star-allowed');
  leftIdbColumn.classList.remove('sce-active');
  rightIdbColumn.classList.remove('sce-active');
  leftSceOverlay.innerHTML = '';
  rightSceOverlay.innerHTML = '';
}

function startNewGame() {
  clearSceState();
  cellGrid = createEmptyCellGrid();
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

function restartGame() {
  clearSceState();
  moveCount = 0;
  movesText.textContent = '0';
  resetTimer();

  cellGrid = createEmptyCellGrid();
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

function triggerStageClearEvent(isAutoSolved) {
  stopTimer();
  isGameActive = false;

  boardGrid.classList.add('sce-triggered');

  // Helical crimson ribbon (#a50000) & Bethlehem Star fly-in appear ONLY on Player-Solve
  if (!isAutoSolved) {
    boardGrid.classList.add('sce-ribbon-allowed');
    launchBethlehemStarFlyIn();
  } else {
    boardGrid.classList.remove('sce-ribbon-allowed', 'sce-star-allowed');
  }

  const rawName = (playerNameInput.value || '').trim();
  const playerName = rawName.length > 0 ? rawName : 'ChristmasAdmirer';

  if (isAutoSolved) {
    leftSceOverlay.innerHTML = `
      <div class="sce-heading">🎅 Ho, Ho, Ho!</div>
      <div class="sce-subtext">Solve it by yourself and Christmas lyrics will be displayed</div>
    `;
    rightSceOverlay.innerHTML = `
      <div class="sce-heading">✨ Solved by Auto-Solver</div>
      <div class="sce-subtext">Click <strong>New Game</strong> or <strong>↻</strong> to play manually!</div>
    `;
  } else {
    const leftEmojis = ['🎄', '❄️', '✨', '🔔', '🎁'];
    const rightEmojis = ['⭐', '🦌', '🕯️', '❄️', '🎶'];

    const renderEmojis = (list, offsetSeed) =>
      `<div class="sce-emoji-row">` +
      list
        .map((em, i) => {
          const dur = (2.3 + ((i + offsetSeed) % 5) * 0.28).toFixed(2);
          const delay = (-((i * 2 + offsetSeed) % 7) * 0.31).toFixed(2);
          return `<span class="sce-emoji" style="--dur:${dur}s; --delay:${delay}s;">${em}</span>`;
        })
        .join('') +
      `</div>`;

    leftSceOverlay.innerHTML = `
      ${renderEmojis(leftEmojis, 1)}
      <div class="sce-lyrics">
        It's the most wonderful time of the year<br/>
        There be much mistletoeing<br/>
        And hearts will be glowing<br/>
        When loved ones are near<br/>
        It's the most wonderful time of the year
      </div>
      ${renderEmojis(rightEmojis, 3)}
    `;

    rightSceOverlay.innerHTML = `
      ${renderEmojis(rightEmojis, 2)}
      <div class="sce-heading">🎄 Solved by ${escapeHtml(playerName)}</div>
      <div class="sce-subtext">
        Time : <strong>${timerText.textContent}</strong><br/>
        Moves : <strong>${moveCount}</strong>
      </div>
      ${renderEmojis(leftEmojis, 4)}
    `;
  }

  leftIdbColumn.classList.add('sce-active');
  rightIdbColumn.classList.add('sce-active');
}

function escapeHtml(str) {
  return str
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function checkVictoryCondition() {
  if (placedPiecesMap.size === pieceCount) {
    triggerStageClearEvent(false);
  }
}

function autoSolvePuzzle() {
  if (!isGameActive) return;

  cellGrid = createEmptyCellGrid();
  placedPiecesMap.clear();
  clearGridPreview();

  pieces.forEach(piece => {
    let pieceEl = document.querySelector(`.puzzle-piece[data-piece-id="${piece.id}"]`);
    if (!pieceEl) {
      pieceEl = createPieceElement(piece, true);
    }
    placePieceOnBoard(
      pieceEl,
      piece,
      piece.targetAnchor.r,
      piece.targetAnchor.c,
      piece.targetAnchor.sub
    );
  });

  triggerStageClearEvent(true);
}

/**
 * ============================================================================
 * TRIANGLE SNAPPING & DRAG-AND-DROP HANDLERS
 * ============================================================================
 */

function computeSnapTarget(clientX, clientY, piece) {
  if (!piece) return null;
  const boardRect = boardGrid.getBoundingClientRect();
  const pieceLeft = clientX - grabOffsetX;
  const pieceTop = clientY - grabOffsetY;

  const anchorCell = piece.cells[0];
  const anchorCentroidX = (pieceLeft - boardRect.left) + anchorCell.localCentroid.x;
  const anchorCentroidY = (pieceTop - boardRect.top) + anchorCell.localCentroid.y;

  let bestTarget = null;
  let minDistSq = Infinity;

  for (const [, geom] of triGeomMap.entries()) {
    if (geom.sub !== anchorCell.sub) continue;

    const dx = anchorCentroidX - geom.centroid.x;
    const dy = anchorCentroidY - geom.centroid.y;
    const distSq = dx * dx + dy * dy;

    if (distSq < minDistSq) {
      minDistSq = distSq;
      bestTarget = { r: geom.r, c: geom.c, sub: geom.sub };
    }
  }

  const maxSnapRadiusSq = (hexW * 0.95) * (hexW * 0.95);
  if (minDistSq > maxSnapRadiusSq) return null;

  return bestTarget;
}

function clearGridPreview() {
  lastSnapTarget = null;
  for (const poly of triPolyMap.values()) {
    poly.classList.remove('preview-valid', 'preview-invalid');
  }
}

function updateGridPreview(clientX, clientY, piece) {
  clearGridPreview();
  const snap = computeSnapTarget(clientX, clientY, piece);
  if (!snap) return;

  lastSnapTarget = snap;
  const translated = getTranslatedTriangles(piece, snap.r, snap.c, snap.sub);
  if (!translated) return;

  const isValid = canPlacePiece(piece, snap.r, snap.c, snap.sub);
  const highlightClass = isValid ? 'preview-valid' : 'preview-invalid';

  for (let i = 0; i < translated.length; i++) {
    const t = translated[i];
    const poly = triPolyMap.get(makeTriKey(t.r, t.c, t.sub));
    if (poly) {
      poly.classList.add(highlightClass);
    }
  }
}

function canPlacePiece(piece, anchorR, anchorC, anchorSub) {
  const translated = getTranslatedTriangles(piece, anchorR, anchorC, anchorSub);
  if (!translated) return false;

  for (let i = 0; i < translated.length; i++) {
    const t = translated[i];
    const key = makeTriKey(t.r, t.c, t.sub);
    if (!validTriSet.has(key)) return false;
    if (cellGrid.get(key) !== null) return false;
  }
  return true;
}

function placePieceOnBoard(element, piece, anchorR, anchorC, anchorSub) {
  const translated = getTranslatedTriangles(piece, anchorR, anchorC, anchorSub);
  if (!translated) return;

  for (let i = 0; i < translated.length; i++) {
    const t = translated[i];
    cellGrid.set(makeTriKey(t.r, t.c, t.sub), piece.id);
  }

  placedPiecesMap.set(piece.id, { anchorR, anchorC, anchorSub });

  const targetAnchorGeom = triGeomMap.get(makeTriKey(anchorR, anchorC, anchorSub));
  const anchorLocalCentroid = piece.cells[0].localCentroid;

  element.classList.remove('is-dragging');
  element.classList.add('is-placed');
  element.style.position = 'absolute';
  element.style.left = `${(targetAnchorGeom.centroid.x - anchorLocalCentroid.x).toFixed(2)}px`;
  element.style.top = `${(targetAnchorGeom.centroid.y - anchorLocalCentroid.y).toFixed(2)}px`;
  boardGrid.appendChild(element);
}

function clearPieceFromGrid(piece, anchorR, anchorC, anchorSub) {
  const translated = getTranslatedTriangles(piece, anchorR, anchorC, anchorSub);
  if (!translated) return;

  for (let i = 0; i < translated.length; i++) {
    const t = translated[i];
    const key = makeTriKey(t.r, t.c, t.sub);
    if (validTriSet.has(key)) {
      cellGrid.set(key, null);
    }
  }
}

function returnPieceToHomeDock(element, piece) {
  element.classList.remove('is-placed', 'is-dragging');
  element.style.position = 'relative';
  element.style.left = 'auto';
  element.style.top = 'auto';
  dockContainers[piece.homeDockIndex].appendChild(element);
}

function onPointerDown(e) {
  if (!isGameActive) return;
  e.preventDefault();

  const pieceEl = e.currentTarget;
  const pieceId = parseInt(pieceEl.dataset.pieceId, 10);
  activeDragPiece = pieces.find(p => p.id === pieceId);
  if (!activeDragPiece) return;

  dragElement = pieceEl;

  const rect = pieceEl.getBoundingClientRect();
  grabOffsetX = (e.clientX - rect.left) / DOCK_PIECE_SCALE;
  grabOffsetY = (e.clientY - rect.top) / DOCK_PIECE_SCALE;

  if (placedPiecesMap.has(pieceId)) {
    const info = placedPiecesMap.get(pieceId);
    clearPieceFromGrid(activeDragPiece, info.anchorR, info.anchorC, info.anchorSub);
    placedPiecesMap.delete(pieceId);
  }

  pieceEl.classList.remove('is-placed');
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

  if (snap && canPlacePiece(activeDragPiece, snap.r, snap.c, snap.sub)) {
    placePieceOnBoard(dragElement, activeDragPiece, snap.r, snap.c, snap.sub);
    moveCount++;
    movesText.textContent = moveCount;
    checkVictoryCondition();
  } else {
    returnPieceToHomeDock(dragElement, activeDragPiece);
  }

  dragElement = null;
  activeDragPiece = null;
}

/**
 * ============================================================================
 * TIMER CONTROLS & BOOTSTRAP
 * ============================================================================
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

pieceCountSelect.addEventListener('change', (e) => {
  pieceCount = parseInt(e.target.value, 10);
  startNewGame();
});

btnNewGame.addEventListener('click', startNewGame);
btnRestartGame.addEventListener('click', restartGame);
btnSolve.addEventListener('click', autoSolvePuzzle);

// Boot Christmas Edition with Bethlehem Star
initBoardDOM();
startNewGame();