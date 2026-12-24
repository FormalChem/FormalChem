/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

import Lean.Environment

open System

/-- Check the public olean of every library source, including the root and domain barrels. -/
public def main : IO UInt32 := do
  let root : FilePath := "FormalChem.lean"
  let files ← FilePath.walkDir "FormalChem"
  let sources := (files.filter (·.extension == some "lean")).push root
  let build : FilePath := ".lake/build/lib/lean"
  let mut verified := 0
  for source in sources do
    let path := build / source.withExtension "olean"
    try
      let (data, _) ← Lean.readModuleData path
      if data.isModule then
        verified := verified + 1
      else
        IO.eprintln s!"{path}: isModule = false"
    catch err =>
      IO.eprintln s!"{path}: {err}"
  IO.println s!"ModuleSystem: {verified}/{sources.size} compiled .olean files verified with \
    isModule = true"
  return if verified == sources.size then 0 else 1
