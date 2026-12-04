import PEqualNP.Defs

/- A circuit of 5 gates found by SAT search; the kernel evaluates it on all 64 inputs. -/
namespace L_meta_143694_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witnessCirc : Circuit := ⟨[⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [7, 9]⟩], 10⟩

set_option maxRecDepth 100000 in
theorem evalAll : ∀ x : Fin 6 → Bool, witnessCirc.eval (List.ofFn x) =
    (fun x : Fin 6 → Bool => (75642964034764 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

theorem fan : FanInTwo witnessCirc := by
  simp [FanInTwo, witnessCirc]

theorem size : witnessCirc.size ≤ 5 := by
  decide

end L_meta_143694_aux

theorem PEqualNP.Outside.L_meta_143694 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (75642964034764 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨L_meta_143694_aux.witnessCirc, L_meta_143694_aux.fan, L_meta_143694_aux.size, L_meta_143694_aux.evalAll⟩
