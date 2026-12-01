// Which levels this browser has solved. Stored locally; if storage is
// unavailable (private window, blocked), progress just isn't remembered.
const PROGRESS_KEY = "leancards.solved";

function solvedLevels() {
  try {
    return new Set(JSON.parse(localStorage.getItem(PROGRESS_KEY) || "[]"));
  } catch {
    return new Set();
  }
}

function markSolved(id) {
  try {
    const s = solvedLevels();
    s.add(id);
    localStorage.setItem(PROGRESS_KEY, JSON.stringify([...s]));
  } catch {
    // not remembered; nothing else to do
  }
}
