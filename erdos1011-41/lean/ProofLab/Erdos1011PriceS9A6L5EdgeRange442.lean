import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange442Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange442Table : List Erdos1011PriceWitness := [
  ⟨442, 2, 6, 2, 40⟩,
  ⟨442, 8, 6, 4, 42⟩,
  ⟨442, 10, 6, 4, 66⟩,
  ⟨442, 16, 6, 4, 42⟩,
  ⟨442, 18, 6, 4, 66⟩,
  ⟨442, 32, 6, 6, 42⟩,
  ⟨442, 34, 6, 6, 66⟩,
  ⟨442, 40, 6, 6, 68⟩,
  ⟨442, 42, 5, 6, 82⟩,
  ⟨442, 48, 6, 6, 68⟩,
  ⟨442, 50, 5, 6, 82⟩,
  ⟨442, 128, 6, 6, 42⟩,
  ⟨442, 130, 6, 6, 66⟩,
  ⟨442, 136, 6, 6, 68⟩,
  ⟨442, 138, 5, 6, 82⟩,
  ⟨442, 144, 6, 6, 68⟩,
  ⟨442, 146, 5, 6, 82⟩,
  ⟨442, 160, 4, 8, 64⟩,
  ⟨442, 162, 4, 8, 76⟩,
  ⟨442, 168, 4, 8, 76⟩,
  ⟨442, 170, 4, 8, 82⟩,
  ⟨442, 176, 4, 8, 76⟩,
  ⟨442, 178, 4, 8, 82⟩,
  ⟨442, 256, 6, 6, 42⟩,
  ⟨442, 258, 6, 6, 66⟩,
  ⟨442, 264, 6, 6, 68⟩,
  ⟨442, 266, 5, 6, 82⟩,
  ⟨442, 272, 6, 6, 68⟩,
  ⟨442, 274, 5, 6, 82⟩,
  ⟨442, 288, 4, 8, 64⟩,
  ⟨442, 290, 4, 8, 76⟩,
  ⟨442, 296, 4, 8, 76⟩,
  ⟨442, 298, 4, 8, 82⟩,
  ⟨442, 304, 4, 8, 76⟩,
  ⟨442, 306, 4, 8, 82⟩,
  ⟨442, 384, 4, 8, 64⟩,
  ⟨442, 386, 4, 8, 76⟩,
  ⟨442, 392, 4, 8, 76⟩,
  ⟨442, 394, 4, 8, 82⟩,
  ⟨442, 400, 4, 8, 76⟩,
  ⟨442, 402, 4, 8, 82⟩,
  ⟨442, 416, 3, 10, 70⟩,
  ⟨442, 418, 2, 10, 74⟩,
  ⟨442, 424, 2, 10, 72⟩,
  ⟨442, 426, 2, 10, 74⟩,
  ⟨442, 432, 2, 10, 72⟩,
  ⟨442, 434, 2, 10, 74⟩]

theorem erdos1011PriceS9A6L5EdgeRange442Keys : erdos1011PriceS9A6L5EdgeRange442Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange442Domain 442 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange442Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange442Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange442 {R J : Nat}
    (hR : 442 ≤ R ∧ R < 443) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange442Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange442Keys erdos1011PriceS9A6L5EdgeRange442Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange442
