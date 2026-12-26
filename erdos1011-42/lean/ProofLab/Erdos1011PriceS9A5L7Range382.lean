import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range382Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range382Table : List Erdos1011PriceWitness := [
  ⟨382, 2, 4, 2, 38⟩,
  ⟨382, 4, 4, 4, 38⟩,
  ⟨382, 8, 4, 4, 38⟩,
  ⟨382, 10, 4, 4, 60⟩,
  ⟨382, 16, 4, 4, 38⟩,
  ⟨382, 18, 4, 4, 60⟩,
  ⟨382, 20, 4, 6, 60⟩,
  ⟨382, 32, 4, 4, 38⟩,
  ⟨382, 34, 4, 4, 60⟩,
  ⟨382, 36, 4, 6, 60⟩,
  ⟨382, 40, 4, 6, 60⟩,
  ⟨382, 42, 4, 6, 76⟩,
  ⟨382, 64, 4, 2, 38⟩,
  ⟨382, 66, 4, 4, 60⟩,
  ⟨382, 68, 4, 4, 60⟩,
  ⟨382, 72, 4, 4, 60⟩,
  ⟨382, 74, 4, 6, 76⟩,
  ⟨382, 80, 4, 4, 60⟩,
  ⟨382, 82, 4, 6, 76⟩,
  ⟨382, 84, 4, 6, 76⟩,
  ⟨382, 256, 4, 4, 38⟩,
  ⟨382, 258, 4, 4, 60⟩,
  ⟨382, 260, 4, 6, 60⟩,
  ⟨382, 264, 4, 6, 60⟩,
  ⟨382, 266, 4, 6, 76⟩,
  ⟨382, 272, 4, 6, 60⟩,
  ⟨382, 274, 4, 6, 76⟩,
  ⟨382, 276, 3, 8, 76⟩,
  ⟨382, 288, 4, 6, 60⟩,
  ⟨382, 290, 4, 6, 76⟩,
  ⟨382, 292, 3, 8, 74⟩,
  ⟨382, 296, 3, 8, 76⟩,
  ⟨382, 298, 3, 8, 85⟩,
  ⟨382, 320, 4, 4, 60⟩,
  ⟨382, 322, 4, 6, 76⟩,
  ⟨382, 324, 4, 6, 76⟩,
  ⟨382, 328, 4, 6, 76⟩,
  ⟨382, 330, 4, 8, 88⟩,
  ⟨382, 336, 4, 6, 76⟩,
  ⟨382, 338, 4, 8, 88⟩,
  ⟨382, 340, 3, 8, 85⟩]

theorem erdos1011PriceS9A5L7Range382Keys : erdos1011PriceS9A5L7Range382Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range382Domain 382 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range382Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range382Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range382 {R J : Nat}
    (hR : 382 ≤ R ∧ R < 383) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range382Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range382Keys erdos1011PriceS9A5L7Range382Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range382
