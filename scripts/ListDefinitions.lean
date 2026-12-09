import NavierStokesMathlib
import Lean

open Lean

-- Собираем все объявления из пространства имён NavierStokes*
def listAllDefinitions : CoreM Unit := do
  let env ← getEnv
  let mut defs : List Name := []
  let mut structs : List Name := []
  let mut inductives : List Name := []

  for (n, info) in env.constants.toList do
    if n.toString.startsWith "NavierStokes" then
      match info with
      | .defnInfo _ => defs := n :: defs
      | .thmInfo _ => defs := n :: defs -- включаем теоремы, если нужно
      | .inductInfo _ => inductives := n :: inductives
      | .ctorInfo _ => structs := n :: structs
      | _ => pure ()

  IO.println "========================================"
  IO.println s!"📦 ВСЕГО ОПРЕДЕЛЕНИЙ И ТЕОРЕМ: {defs.length}"
  IO.println s!"🏗️  СТРУКТУР И ИНДУКТИВНЫХ ТИПОВ: {inductives.length}"
  IO.println "========================================"

  IO.println "\n📝 ОПРЕДЕЛЕНИЯ И ТЕОРЕМЫ:"
  for d in defs.reverse do
    IO.println s!"  - {d}"

  IO.println "\n🏗️  СТРУКТУРЫ И ТИПЫ:"
  for i in inductives.reverse do
    IO.println s!"  - {i}"

#eval! listAllDefinitions
