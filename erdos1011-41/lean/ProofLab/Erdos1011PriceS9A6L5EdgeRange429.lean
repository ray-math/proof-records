import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange429Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange429Table : List Erdos1011PriceWitness := [
  ⟨429, 1, 6, 2, 40⟩,
  ⟨429, 4, 6, 4, 42⟩,
  ⟨429, 5, 6, 4, 66⟩,
  ⟨429, 8, 6, 4, 42⟩,
  ⟨429, 9, 6, 4, 66⟩,
  ⟨429, 32, 6, 6, 42⟩,
  ⟨429, 33, 6, 6, 66⟩,
  ⟨429, 36, 6, 6, 68⟩,
  ⟨429, 37, 5, 6, 82⟩,
  ⟨429, 40, 6, 6, 68⟩,
  ⟨429, 41, 5, 6, 82⟩,
  ⟨429, 128, 6, 6, 42⟩,
  ⟨429, 129, 6, 6, 66⟩,
  ⟨429, 132, 6, 6, 68⟩,
  ⟨429, 133, 5, 6, 82⟩,
  ⟨429, 136, 6, 6, 68⟩,
  ⟨429, 137, 5, 6, 82⟩,
  ⟨429, 160, 4, 8, 64⟩,
  ⟨429, 161, 4, 8, 76⟩,
  ⟨429, 164, 4, 8, 76⟩,
  ⟨429, 165, 4, 8, 82⟩,
  ⟨429, 168, 4, 8, 76⟩,
  ⟨429, 169, 4, 8, 82⟩,
  ⟨429, 256, 6, 6, 42⟩,
  ⟨429, 257, 6, 6, 66⟩,
  ⟨429, 260, 6, 6, 68⟩,
  ⟨429, 261, 5, 6, 82⟩,
  ⟨429, 264, 6, 6, 68⟩,
  ⟨429, 265, 5, 6, 82⟩,
  ⟨429, 288, 4, 8, 64⟩,
  ⟨429, 289, 4, 8, 76⟩,
  ⟨429, 292, 4, 8, 76⟩,
  ⟨429, 293, 4, 8, 82⟩,
  ⟨429, 296, 4, 8, 76⟩,
  ⟨429, 297, 4, 8, 82⟩,
  ⟨429, 384, 4, 8, 64⟩,
  ⟨429, 385, 4, 8, 76⟩,
  ⟨429, 388, 4, 8, 76⟩,
  ⟨429, 389, 4, 8, 82⟩,
  ⟨429, 392, 4, 8, 76⟩,
  ⟨429, 393, 4, 8, 82⟩,
  ⟨429, 416, 3, 10, 70⟩,
  ⟨429, 417, 2, 10, 74⟩,
  ⟨429, 420, 2, 10, 72⟩,
  ⟨429, 421, 2, 10, 74⟩,
  ⟨429, 424, 2, 10, 72⟩,
  ⟨429, 425, 2, 10, 74⟩]

theorem erdos1011PriceS9A6L5EdgeRange429Keys : erdos1011PriceS9A6L5EdgeRange429Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange429Domain 429 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange429Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange429Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange429 {R J : Nat}
    (hR : 429 ≤ R ∧ R < 430) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange429Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange429Keys erdos1011PriceS9A6L5EdgeRange429Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange429
