import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange496Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange496Table : List Erdos1011PriceWitness := [
  ⟨496, 16, 6, 4, 28⟩,
  ⟨496, 32, 6, 6, 30⟩,
  ⟨496, 48, 6, 6, 48⟩,
  ⟨496, 64, 6, 6, 30⟩,
  ⟨496, 80, 6, 6, 48⟩,
  ⟨496, 96, 4, 8, 52⟩,
  ⟨496, 112, 4, 8, 60⟩,
  ⟨496, 128, 6, 6, 30⟩,
  ⟨496, 144, 6, 6, 48⟩,
  ⟨496, 160, 4, 8, 52⟩,
  ⟨496, 176, 4, 8, 60⟩,
  ⟨496, 192, 4, 8, 52⟩,
  ⟨496, 208, 4, 8, 60⟩,
  ⟨496, 224, 4, 8, 60⟩,
  ⟨496, 240, 4, 10, 62⟩,
  ⟨496, 256, 6, 6, 30⟩,
  ⟨496, 272, 6, 6, 48⟩,
  ⟨496, 288, 4, 8, 52⟩,
  ⟨496, 304, 4, 8, 60⟩,
  ⟨496, 320, 4, 8, 52⟩,
  ⟨496, 336, 4, 8, 60⟩,
  ⟨496, 352, 4, 8, 60⟩,
  ⟨496, 368, 4, 10, 62⟩,
  ⟨496, 384, 4, 8, 52⟩,
  ⟨496, 400, 4, 8, 60⟩,
  ⟨496, 416, 4, 8, 60⟩,
  ⟨496, 432, 4, 10, 62⟩,
  ⟨496, 448, 4, 8, 60⟩,
  ⟨496, 464, 4, 10, 62⟩,
  ⟨496, 480, 0, 12, 58⟩,
  ⟨496, 496, 0, 10, 60⟩,
  ⟨497, 1, 4, 4, 32⟩,
  ⟨497, 16, 4, 4, 32⟩,
  ⟨497, 32, 4, 4, 32⟩,
  ⟨497, 33, 4, 6, 50⟩,
  ⟨497, 48, 4, 6, 50⟩,
  ⟨497, 64, 4, 4, 32⟩,
  ⟨497, 65, 4, 6, 50⟩,
  ⟨497, 80, 4, 6, 50⟩,
  ⟨497, 96, 4, 6, 50⟩,
  ⟨497, 97, 4, 6, 64⟩,
  ⟨497, 112, 4, 6, 64⟩,
  ⟨497, 128, 4, 4, 32⟩,
  ⟨497, 129, 4, 6, 50⟩,
  ⟨497, 144, 4, 6, 50⟩,
  ⟨497, 160, 4, 6, 50⟩,
  ⟨497, 161, 4, 6, 64⟩,
  ⟨497, 176, 4, 6, 64⟩,
  ⟨497, 192, 4, 6, 50⟩,
  ⟨497, 193, 4, 6, 64⟩,
  ⟨497, 208, 4, 6, 64⟩,
  ⟨497, 224, 3, 8, 64⟩,
  ⟨497, 225, 3, 9, 71⟩,
  ⟨497, 240, 3, 9, 71⟩,
  ⟨497, 256, 4, 4, 32⟩,
  ⟨497, 257, 4, 6, 50⟩,
  ⟨497, 272, 4, 6, 50⟩,
  ⟨497, 288, 4, 6, 50⟩,
  ⟨497, 289, 4, 6, 64⟩,
  ⟨497, 304, 4, 6, 64⟩,
  ⟨497, 320, 4, 6, 50⟩,
  ⟨497, 321, 4, 6, 64⟩,
  ⟨497, 336, 4, 6, 64⟩,
  ⟨497, 352, 3, 8, 64⟩,
  ⟨497, 353, 3, 9, 71⟩,
  ⟨497, 368, 3, 9, 71⟩,
  ⟨497, 384, 4, 6, 50⟩,
  ⟨497, 385, 4, 6, 64⟩,
  ⟨497, 400, 4, 6, 64⟩,
  ⟨497, 416, 3, 8, 64⟩,
  ⟨497, 417, 3, 9, 71⟩,
  ⟨497, 432, 3, 9, 71⟩,
  ⟨497, 448, 3, 8, 64⟩,
  ⟨497, 449, 3, 9, 71⟩,
  ⟨497, 464, 3, 9, 71⟩,
  ⟨497, 480, 2, 10, 66⟩,
  ⟨497, 481, 0, 10, 70⟩,
  ⟨497, 496, 0, 10, 70⟩]

theorem erdos1011PriceS9A6L5EdgeRange496Keys : erdos1011PriceS9A6L5EdgeRange496Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange496Domain 496 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange496Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange496Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange496 {R J : Nat}
    (hR : 496 ≤ R ∧ R < 498) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange496Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange496Keys erdos1011PriceS9A6L5EdgeRange496Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange496
