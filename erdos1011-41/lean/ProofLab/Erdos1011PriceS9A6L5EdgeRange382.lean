import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange382Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange382Table : List Erdos1011PriceWitness := [
  ⟨382, 2, 4, 2, 38⟩,
  ⟨382, 4, 4, 4, 38⟩,
  ⟨382, 8, 4, 4, 38⟩,
  ⟨382, 10, 4, 4, 60⟩,
  ⟨382, 16, 4, 2, 38⟩,
  ⟨382, 18, 4, 4, 60⟩,
  ⟨382, 20, 4, 4, 60⟩,
  ⟨382, 32, 4, 4, 38⟩,
  ⟨382, 34, 4, 4, 60⟩,
  ⟨382, 36, 4, 6, 60⟩,
  ⟨382, 40, 4, 6, 60⟩,
  ⟨382, 42, 4, 6, 76⟩,
  ⟨382, 48, 4, 4, 60⟩,
  ⟨382, 50, 4, 6, 76⟩,
  ⟨382, 52, 4, 6, 76⟩,
  ⟨382, 64, 4, 4, 38⟩,
  ⟨382, 66, 4, 4, 60⟩,
  ⟨382, 68, 4, 6, 60⟩,
  ⟨382, 72, 4, 6, 60⟩,
  ⟨382, 74, 4, 6, 76⟩,
  ⟨382, 80, 4, 4, 60⟩,
  ⟨382, 82, 4, 6, 76⟩,
  ⟨382, 84, 4, 6, 76⟩,
  ⟨382, 96, 4, 6, 60⟩,
  ⟨382, 98, 4, 6, 76⟩,
  ⟨382, 100, 3, 8, 77⟩,
  ⟨382, 104, 3, 8, 77⟩,
  ⟨382, 106, 3, 8, 87⟩,
  ⟨382, 112, 4, 6, 76⟩,
  ⟨382, 114, 4, 8, 88⟩,
  ⟨382, 116, 3, 8, 87⟩,
  ⟨382, 256, 4, 4, 38⟩,
  ⟨382, 258, 4, 4, 60⟩,
  ⟨382, 260, 4, 6, 60⟩,
  ⟨382, 264, 4, 6, 60⟩,
  ⟨382, 266, 4, 6, 76⟩,
  ⟨382, 272, 4, 4, 60⟩,
  ⟨382, 274, 4, 6, 76⟩,
  ⟨382, 276, 4, 6, 76⟩,
  ⟨382, 288, 4, 6, 60⟩,
  ⟨382, 290, 4, 6, 76⟩,
  ⟨382, 292, 3, 8, 77⟩,
  ⟨382, 296, 3, 8, 77⟩,
  ⟨382, 298, 3, 8, 87⟩,
  ⟨382, 304, 4, 6, 76⟩,
  ⟨382, 306, 4, 8, 88⟩,
  ⟨382, 308, 3, 8, 87⟩,
  ⟨382, 320, 4, 6, 60⟩,
  ⟨382, 322, 4, 6, 76⟩,
  ⟨382, 324, 3, 8, 77⟩,
  ⟨382, 328, 3, 8, 77⟩,
  ⟨382, 330, 3, 8, 87⟩,
  ⟨382, 336, 4, 6, 76⟩,
  ⟨382, 338, 4, 8, 88⟩,
  ⟨382, 340, 3, 8, 87⟩,
  ⟨382, 352, 3, 8, 76⟩,
  ⟨382, 354, 2, 10, 84⟩,
  ⟨382, 356, 2, 10, 82⟩,
  ⟨382, 360, 2, 10, 82⟩,
  ⟨382, 362, 2, 10, 86⟩,
  ⟨382, 368, 2, 10, 84⟩,
  ⟨382, 370, 2, 10, 88⟩,
  ⟨382, 372, 2, 10, 86⟩]

theorem erdos1011PriceS9A6L5EdgeRange382Keys : erdos1011PriceS9A6L5EdgeRange382Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange382Domain 382 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange382Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange382Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange382 {R J : Nat}
    (hR : 382 ≤ R ∧ R < 383) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange382Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange382Keys erdos1011PriceS9A6L5EdgeRange382Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange382
