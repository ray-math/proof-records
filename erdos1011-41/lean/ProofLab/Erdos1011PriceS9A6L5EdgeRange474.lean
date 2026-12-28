import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange474Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange474Table : List Erdos1011PriceWitness := [
  ⟨474, 2, 6, 2, 40⟩,
  ⟨474, 8, 6, 4, 42⟩,
  ⟨474, 10, 6, 4, 66⟩,
  ⟨474, 16, 6, 4, 42⟩,
  ⟨474, 18, 6, 4, 66⟩,
  ⟨474, 64, 6, 6, 42⟩,
  ⟨474, 66, 6, 6, 66⟩,
  ⟨474, 72, 6, 6, 68⟩,
  ⟨474, 74, 5, 6, 82⟩,
  ⟨474, 80, 6, 6, 68⟩,
  ⟨474, 82, 5, 6, 82⟩,
  ⟨474, 128, 6, 6, 42⟩,
  ⟨474, 130, 6, 6, 66⟩,
  ⟨474, 136, 6, 6, 68⟩,
  ⟨474, 138, 5, 6, 82⟩,
  ⟨474, 144, 6, 6, 68⟩,
  ⟨474, 146, 5, 6, 82⟩,
  ⟨474, 192, 4, 8, 64⟩,
  ⟨474, 194, 4, 8, 76⟩,
  ⟨474, 200, 4, 8, 76⟩,
  ⟨474, 202, 4, 8, 82⟩,
  ⟨474, 208, 4, 8, 76⟩,
  ⟨474, 210, 4, 8, 82⟩,
  ⟨474, 256, 6, 6, 42⟩,
  ⟨474, 258, 6, 6, 66⟩,
  ⟨474, 264, 6, 6, 68⟩,
  ⟨474, 266, 5, 6, 82⟩,
  ⟨474, 272, 6, 6, 68⟩,
  ⟨474, 274, 5, 6, 82⟩,
  ⟨474, 320, 4, 8, 64⟩,
  ⟨474, 322, 4, 8, 76⟩,
  ⟨474, 328, 4, 8, 76⟩,
  ⟨474, 330, 4, 8, 82⟩,
  ⟨474, 336, 4, 8, 76⟩,
  ⟨474, 338, 4, 8, 82⟩,
  ⟨474, 384, 4, 8, 64⟩,
  ⟨474, 386, 4, 8, 76⟩,
  ⟨474, 392, 4, 8, 76⟩,
  ⟨474, 394, 4, 8, 82⟩,
  ⟨474, 400, 4, 8, 76⟩,
  ⟨474, 402, 4, 8, 82⟩,
  ⟨474, 448, 3, 10, 70⟩,
  ⟨474, 450, 2, 10, 74⟩,
  ⟨474, 456, 2, 10, 72⟩,
  ⟨474, 458, 2, 10, 74⟩,
  ⟨474, 464, 2, 10, 72⟩,
  ⟨474, 466, 2, 10, 74⟩]

theorem erdos1011PriceS9A6L5EdgeRange474Keys : erdos1011PriceS9A6L5EdgeRange474Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange474Domain 474 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange474Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange474Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange474 {R J : Nat}
    (hR : 474 ≤ R ∧ R < 475) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange474Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange474Keys erdos1011PriceS9A6L5EdgeRange474Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange474
