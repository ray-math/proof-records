import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range496Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range496Table : List Erdos1011PriceWitness := [
  ⟨496, 16, 6, 4, 30⟩,
  ⟨496, 32, 6, 6, 30⟩,
  ⟨496, 64, 6, 4, 30⟩,
  ⟨496, 80, 6, 6, 48⟩,
  ⟨496, 128, 6, 6, 30⟩,
  ⟨496, 144, 6, 6, 50⟩,
  ⟨496, 160, 4, 8, 50⟩,
  ⟨496, 192, 6, 6, 50⟩,
  ⟨496, 208, 4, 8, 60⟩,
  ⟨496, 256, 6, 6, 30⟩,
  ⟨496, 272, 6, 6, 50⟩,
  ⟨496, 288, 4, 8, 50⟩,
  ⟨496, 320, 6, 6, 50⟩,
  ⟨496, 336, 4, 8, 60⟩,
  ⟨496, 384, 4, 8, 50⟩,
  ⟨496, 400, 4, 8, 56⟩,
  ⟨496, 416, 4, 8, 52⟩,
  ⟨496, 448, 4, 8, 56⟩,
  ⟨496, 464, 4, 8, 54⟩,
  ⟨497, 1, 4, 4, 32⟩,
  ⟨497, 16, 4, 4, 32⟩,
  ⟨497, 17, 4, 4, 50⟩,
  ⟨497, 32, 4, 4, 32⟩,
  ⟨497, 33, 4, 6, 50⟩,
  ⟨497, 64, 4, 4, 32⟩,
  ⟨497, 80, 4, 6, 50⟩,
  ⟨497, 128, 4, 4, 32⟩,
  ⟨497, 129, 4, 6, 50⟩,
  ⟨497, 144, 4, 6, 50⟩,
  ⟨497, 145, 4, 6, 62⟩,
  ⟨497, 160, 4, 6, 50⟩,
  ⟨497, 161, 4, 6, 64⟩,
  ⟨497, 192, 4, 6, 50⟩,
  ⟨497, 208, 4, 6, 64⟩,
  ⟨497, 256, 4, 4, 32⟩,
  ⟨497, 257, 4, 6, 50⟩,
  ⟨497, 272, 4, 6, 50⟩,
  ⟨497, 273, 4, 6, 62⟩,
  ⟨497, 288, 4, 6, 50⟩,
  ⟨497, 289, 4, 6, 64⟩,
  ⟨497, 320, 4, 6, 50⟩,
  ⟨497, 336, 4, 6, 64⟩,
  ⟨497, 384, 4, 6, 50⟩,
  ⟨497, 385, 4, 6, 64⟩,
  ⟨497, 400, 4, 6, 64⟩,
  ⟨497, 401, 2, 8, 68⟩,
  ⟨497, 416, 3, 8, 61⟩,
  ⟨497, 417, 3, 8, 64⟩,
  ⟨497, 448, 3, 8, 61⟩,
  ⟨497, 464, 3, 8, 64⟩]

theorem erdos1011PriceS9A4L7Range496Keys : erdos1011PriceS9A4L7Range496Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range496Domain 496 2 := by decide +kernel

theorem erdos1011PriceS9A4L7Range496Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range496Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range496 {R J : Nat}
    (hR : 496 ≤ R ∧ R < 498) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range496Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range496Keys erdos1011PriceS9A4L7Range496Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range496
