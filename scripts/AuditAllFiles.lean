import NavierStokesMathlib
import Lean

open Lean

-- Собираем все имена констант из пространства имён NavierStokes*
def getAllTheorems : CoreM (List Name) := do
  let env ← getEnv
  let mut names := []
  for (n, _) in env.constants.toList do
    if n.toString.startsWith "NavierStokes" then
      names := n :: names
  return names

-- Проверяем аксиомы для каждой теоремы
def auditAll : CoreM Unit := do
  let theorems ← getAllTheorems
  IO.println s!"Всего найдено констант в пространстве NavierStokes: {theorems.length}"

  let mut axiomsSet : Std.HashSet Name := {}
  let mut sorryCount := 0
  let mut customCount := 0

  for thm in theorems do
    let axioms ← collectAxioms thm
    for ax in axioms do
      axiomsSet := axiomsSet.insert ax
    if axioms.contains `sorryAx then
      sorryCount := sorryCount + 1
      IO.println s!"❌ НАЙДЕН sorryAx в: {thm}"
    -- Проверяем на пользовательские аксиомы (не стандартные)
    let custom := axioms.filter (fun ax =>
      ax != `propext && ax != `Classical.choice && ax != `Quot.sound && ax != `sorryAx)
    if custom.size > 0 then   -- ИСПРАВЛЕНО: .size вместо .length
      customCount := customCount + 1
      IO.println s!"⚠️ Пользовательские аксиомы в {thm}: {custom}"

  IO.println "========================================"
  IO.println s!"Всего констант: {theorems.length}"
  IO.println s!"Уникальных аксиом: {axiomsSet.size}"
  IO.println s!"Теорем с sorryAx: {sorryCount}"
  IO.println s!"Теорем с пользовательскими аксиомами: {customCount}"
  IO.println "========================================"
  IO.println "Список уникальных аксиом:"
  for ax in axiomsSet.toList do
    IO.println s!"  - {ax}"
  if sorryCount == 0 && customCount == 0 then
    IO.println "✅ СТАТУС: ИДЕАЛЬНО (все теоремы чисты)"
  else
    IO.println "❌ СТАТУС: ОБНАРУЖЕНЫ ПРОБЛЕМЫ!"

#eval! auditAll
