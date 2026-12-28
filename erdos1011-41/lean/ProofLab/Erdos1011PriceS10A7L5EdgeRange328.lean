import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange328Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange328Table : List Erdos1011PriceWitness := [
  ⟨328, 8, 10, 10, 42⟩,
  ⟨328, 64, 10, 12, 38⟩,
  ⟨328, 72, 10, 12, 50⟩,
  ⟨328, 256, 10, 12, 38⟩,
  ⟨328, 264, 10, 12, 50⟩,
  ⟨328, 320, 8, 14, 48⟩,
  ⟨328, 328, 0, 14, 42⟩,
  ⟨329, 1, 10, 8, 48⟩,
  ⟨329, 8, 10, 8, 48⟩,
  ⟨329, 9, 10, 10, 68⟩,
  ⟨329, 64, 10, 12, 46⟩,
  ⟨329, 65, 10, 12, 68⟩,
  ⟨329, 72, 10, 12, 68⟩,
  ⟨329, 73, 10, 12, 70⟩,
  ⟨329, 256, 10, 12, 46⟩,
  ⟨329, 257, 10, 12, 68⟩,
  ⟨329, 264, 10, 12, 68⟩,
  ⟨329, 265, 10, 12, 70⟩,
  ⟨329, 320, 8, 12, 64⟩,
  ⟨329, 321, 8, 12, 68⟩,
  ⟨329, 328, 8, 12, 68⟩,
  ⟨329, 329, 0, 14, 56⟩,
  ⟨330, 2, 10, 8, 48⟩,
  ⟨330, 8, 10, 8, 48⟩,
  ⟨330, 10, 10, 10, 68⟩,
  ⟨330, 64, 10, 12, 46⟩,
  ⟨330, 66, 10, 12, 68⟩,
  ⟨330, 72, 10, 12, 68⟩,
  ⟨330, 74, 10, 12, 70⟩,
  ⟨330, 256, 10, 12, 46⟩,
  ⟨330, 258, 10, 12, 68⟩,
  ⟨330, 264, 10, 12, 68⟩,
  ⟨330, 266, 10, 12, 70⟩,
  ⟨330, 320, 8, 12, 64⟩,
  ⟨330, 322, 8, 12, 68⟩,
  ⟨330, 328, 8, 12, 68⟩,
  ⟨330, 330, 0, 14, 56⟩,
  ⟨331, 1, 10, 8, 54⟩,
  ⟨331, 2, 10, 8, 54⟩,
  ⟨331, 8, 10, 6, 52⟩,
  ⟨331, 9, 10, 8, 84⟩,
  ⟨331, 10, 10, 8, 84⟩,
  ⟨331, 64, 10, 10, 54⟩,
  ⟨331, 65, 10, 10, 86⟩,
  ⟨331, 66, 10, 10, 86⟩,
  ⟨331, 72, 10, 10, 84⟩,
  ⟨331, 73, 10, 10, 98⟩,
  ⟨331, 74, 10, 10, 98⟩,
  ⟨331, 256, 10, 10, 54⟩,
  ⟨331, 257, 10, 10, 86⟩,
  ⟨331, 258, 10, 10, 86⟩,
  ⟨331, 264, 10, 10, 84⟩,
  ⟨331, 265, 10, 10, 98⟩,
  ⟨331, 266, 10, 10, 98⟩,
  ⟨331, 320, 8, 12, 78⟩,
  ⟨331, 321, 6, 12, 90⟩,
  ⟨331, 322, 6, 12, 90⟩,
  ⟨331, 328, 8, 12, 90⟩,
  ⟨331, 329, 8, 12, 88⟩,
  ⟨331, 330, 8, 12, 88⟩,
  ⟨332, 4, 10, 10, 44⟩,
  ⟨332, 8, 10, 10, 44⟩,
  ⟨332, 64, 10, 10, 44⟩,
  ⟨332, 68, 10, 12, 66⟩,
  ⟨332, 72, 10, 12, 66⟩,
  ⟨332, 256, 10, 10, 44⟩,
  ⟨332, 260, 10, 12, 66⟩,
  ⟨332, 264, 10, 12, 66⟩,
  ⟨332, 320, 8, 12, 66⟩,
  ⟨332, 324, 8, 12, 70⟩,
  ⟨332, 328, 8, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange328Keys : erdos1011PriceS10A7L5EdgeRange328Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange328Domain 328 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange328Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange328Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange328 {R J : Nat}
    (hR : 328 ≤ R ∧ R < 333) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange328Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange328Keys erdos1011PriceS10A7L5EdgeRange328Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange328
