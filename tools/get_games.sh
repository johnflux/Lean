#!/bin/sh
# Fetch the lean4game games listed in lean4game's README into games/ (not
# committed: each is its own project, under its own licence).
cd "$(dirname "$0")/../games" 2>/dev/null || { mkdir -p "$(dirname "$0")/../games" && cd "$(dirname "$0")/../games"; }
for repo in \
  k88-b/numbertheorygame \
  leanprover-community/nng4 \
  djvelleman/stg4 \
  trequetrum/lean4game-logic \
  jadabouhawili/knightsandknaves-lean4game \
  mmasdeu/geometry \
  zrtmrh/linearalgebragame \
  alexkontorovich/realanalysisgame \
  emilyriehl/reintroductiontoproofs \
  hhu-adam/robo \
  GitHubAvailable/ProgramVerificationGame \
  andrewpringle/LEAN-Server-Vector-Calculus-Game
do
  name=$(basename "$repo")
  if [ -d "$name" ]; then git -C "$name" pull -q --ff-only; else git clone -q --depth 1 "https://github.com/$repo.git" "$name"; fi
  echo "$name"
done
