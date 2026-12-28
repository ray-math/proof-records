import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange431Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange431Table : List Erdos1011PriceWitness := [
  ⟨431, 1, 4, 2, 38⟩,
  ⟨431, 2, 4, 4, 38⟩,
  ⟨431, 4, 4, 4, 38⟩,
  ⟨431, 5, 4, 4, 60⟩,
  ⟨431, 8, 4, 2, 38⟩,
  ⟨431, 9, 4, 4, 60⟩,
  ⟨431, 10, 4, 4, 60⟩,
  ⟨431, 32, 4, 4, 38⟩,
  ⟨431, 33, 4, 4, 60⟩,
  ⟨431, 34, 4, 6, 60⟩,
  ⟨431, 36, 4, 6, 60⟩,
  ⟨431, 37, 4, 6, 76⟩,
  ⟨431, 40, 4, 4, 60⟩,
  ⟨431, 41, 4, 6, 76⟩,
  ⟨431, 42, 4, 6, 76⟩,
  ⟨431, 128, 4, 4, 38⟩,
  ⟨431, 129, 4, 4, 60⟩,
  ⟨431, 130, 4, 6, 60⟩,
  ⟨431, 132, 4, 6, 60⟩,
  ⟨431, 133, 4, 6, 76⟩,
  ⟨431, 136, 4, 4, 60⟩,
  ⟨431, 137, 4, 6, 76⟩,
  ⟨431, 138, 4, 6, 76⟩,
  ⟨431, 160, 4, 6, 60⟩,
  ⟨431, 161, 4, 6, 76⟩,
  ⟨431, 162, 3, 8, 77⟩,
  ⟨431, 164, 3, 8, 77⟩,
  ⟨431, 165, 3, 8, 87⟩,
  ⟨431, 168, 4, 6, 76⟩,
  ⟨431, 169, 4, 8, 88⟩,
  ⟨431, 170, 3, 8, 87⟩,
  ⟨431, 256, 4, 4, 38⟩,
  ⟨431, 257, 4, 4, 60⟩,
  ⟨431, 258, 4, 6, 60⟩,
  ⟨431, 260, 4, 6, 60⟩,
  ⟨431, 261, 4, 6, 76⟩,
  ⟨431, 264, 4, 4, 60⟩,
  ⟨431, 265, 4, 6, 76⟩,
  ⟨431, 266, 4, 6, 76⟩,
  ⟨431, 288, 4, 6, 60⟩,
  ⟨431, 289, 4, 6, 76⟩,
  ⟨431, 290, 3, 8, 77⟩,
  ⟨431, 292, 3, 8, 77⟩,
  ⟨431, 293, 3, 8, 87⟩,
  ⟨431, 296, 4, 6, 76⟩,
  ⟨431, 297, 4, 8, 88⟩,
  ⟨431, 298, 3, 8, 87⟩,
  ⟨431, 384, 4, 6, 60⟩,
  ⟨431, 385, 4, 6, 76⟩,
  ⟨431, 386, 3, 8, 77⟩,
  ⟨431, 388, 3, 8, 77⟩,
  ⟨431, 389, 3, 8, 87⟩,
  ⟨431, 392, 4, 6, 76⟩,
  ⟨431, 393, 4, 8, 88⟩,
  ⟨431, 394, 3, 8, 87⟩,
  ⟨431, 416, 3, 8, 76⟩,
  ⟨431, 417, 2, 10, 84⟩,
  ⟨431, 418, 2, 10, 82⟩,
  ⟨431, 420, 2, 10, 82⟩,
  ⟨431, 421, 2, 10, 86⟩,
  ⟨431, 424, 2, 10, 84⟩,
  ⟨431, 425, 2, 10, 88⟩,
  ⟨431, 426, 2, 10, 86⟩,
  ⟨432, 16, 8, 6, 30⟩,
  ⟨432, 32, 8, 8, 32⟩,
  ⟨432, 48, 8, 8, 48⟩,
  ⟨432, 128, 8, 8, 32⟩,
  ⟨432, 144, 8, 8, 48⟩,
  ⟨432, 160, 6, 10, 50⟩,
  ⟨432, 176, 6, 10, 54⟩,
  ⟨432, 256, 8, 8, 32⟩,
  ⟨432, 272, 8, 8, 48⟩,
  ⟨432, 288, 6, 10, 50⟩,
  ⟨432, 304, 6, 10, 54⟩,
  ⟨432, 384, 6, 10, 50⟩,
  ⟨432, 400, 6, 10, 54⟩,
  ⟨432, 416, 4, 10, 52⟩,
  ⟨432, 432, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange431Keys : erdos1011PriceS9A6L5EdgeRange431Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange431Domain 431 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange431Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange431Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange431 {R J : Nat}
    (hR : 431 ≤ R ∧ R < 433) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange431Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange431Keys erdos1011PriceS9A6L5EdgeRange431Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange431
