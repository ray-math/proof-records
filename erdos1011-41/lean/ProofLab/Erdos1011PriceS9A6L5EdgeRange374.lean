import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange374Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange374Table : List Erdos1011PriceWitness := [
  ⟨374, 2, 6, 4, 42⟩,
  ⟨374, 4, 6, 4, 42⟩,
  ⟨374, 16, 6, 2, 40⟩,
  ⟨374, 18, 6, 4, 66⟩,
  ⟨374, 20, 6, 4, 66⟩,
  ⟨374, 32, 6, 6, 42⟩,
  ⟨374, 34, 6, 6, 68⟩,
  ⟨374, 36, 6, 6, 68⟩,
  ⟨374, 48, 6, 6, 66⟩,
  ⟨374, 50, 5, 6, 82⟩,
  ⟨374, 52, 5, 6, 82⟩,
  ⟨374, 64, 6, 6, 42⟩,
  ⟨374, 66, 6, 6, 68⟩,
  ⟨374, 68, 6, 6, 68⟩,
  ⟨374, 80, 6, 6, 66⟩,
  ⟨374, 82, 5, 6, 82⟩,
  ⟨374, 84, 5, 6, 82⟩,
  ⟨374, 96, 4, 8, 64⟩,
  ⟨374, 98, 4, 8, 76⟩,
  ⟨374, 100, 4, 8, 76⟩,
  ⟨374, 112, 4, 8, 76⟩,
  ⟨374, 114, 4, 8, 82⟩,
  ⟨374, 116, 4, 8, 82⟩,
  ⟨374, 256, 6, 6, 42⟩,
  ⟨374, 258, 6, 6, 68⟩,
  ⟨374, 260, 6, 6, 68⟩,
  ⟨374, 272, 6, 6, 66⟩,
  ⟨374, 274, 5, 6, 82⟩,
  ⟨374, 276, 5, 6, 82⟩,
  ⟨374, 288, 4, 8, 64⟩,
  ⟨374, 290, 4, 8, 76⟩,
  ⟨374, 292, 4, 8, 76⟩,
  ⟨374, 304, 4, 8, 76⟩,
  ⟨374, 306, 4, 8, 82⟩,
  ⟨374, 308, 4, 8, 82⟩,
  ⟨374, 320, 4, 8, 64⟩,
  ⟨374, 322, 4, 8, 76⟩,
  ⟨374, 324, 4, 8, 76⟩,
  ⟨374, 336, 4, 8, 76⟩,
  ⟨374, 338, 4, 8, 82⟩,
  ⟨374, 340, 4, 8, 82⟩,
  ⟨374, 352, 3, 10, 70⟩,
  ⟨374, 354, 2, 10, 72⟩,
  ⟨374, 356, 2, 10, 72⟩,
  ⟨374, 368, 2, 10, 74⟩,
  ⟨374, 370, 2, 10, 74⟩,
  ⟨374, 372, 2, 10, 74⟩]

theorem erdos1011PriceS9A6L5EdgeRange374Keys : erdos1011PriceS9A6L5EdgeRange374Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange374Domain 374 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange374Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange374Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange374 {R J : Nat}
    (hR : 374 ≤ R ∧ R < 375) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange374Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange374Keys erdos1011PriceS9A6L5EdgeRange374Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange374
