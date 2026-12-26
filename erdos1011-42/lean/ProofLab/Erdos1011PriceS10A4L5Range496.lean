import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range496Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range496Table : List Erdos1011PriceWitness := [
  ⟨496, 16, 8, 6, 38⟩,
  ⟨496, 32, 8, 8, 40⟩,
  ⟨496, 48, 8, 8, 64⟩,
  ⟨496, 64, 8, 8, 40⟩,
  ⟨496, 80, 8, 8, 64⟩,
  ⟨496, 96, 6, 8, 64⟩,
  ⟨496, 112, 6, 8, 72⟩,
  ⟨496, 128, 8, 8, 40⟩,
  ⟨496, 144, 8, 8, 64⟩,
  ⟨496, 160, 6, 8, 64⟩,
  ⟨496, 176, 6, 8, 72⟩,
  ⟨496, 192, 6, 8, 64⟩,
  ⟨496, 208, 6, 8, 72⟩,
  ⟨496, 224, 6, 8, 66⟩,
  ⟨496, 240, 6, 8, 62⟩,
  ⟨496, 256, 8, 8, 40⟩,
  ⟨496, 272, 8, 8, 64⟩,
  ⟨496, 288, 6, 8, 64⟩,
  ⟨496, 304, 6, 8, 72⟩,
  ⟨496, 320, 6, 8, 64⟩,
  ⟨496, 336, 6, 8, 72⟩,
  ⟨496, 352, 6, 8, 66⟩,
  ⟨496, 368, 6, 8, 62⟩,
  ⟨496, 384, 6, 8, 64⟩,
  ⟨496, 400, 6, 8, 72⟩,
  ⟨496, 416, 6, 8, 66⟩,
  ⟨496, 432, 6, 8, 62⟩,
  ⟨496, 448, 6, 8, 66⟩,
  ⟨496, 464, 6, 8, 62⟩,
  ⟨496, 480, 4, 8, 52⟩,
  ⟨497, 1, 6, 6, 44⟩,
  ⟨497, 16, 6, 6, 44⟩,
  ⟨497, 32, 6, 6, 44⟩,
  ⟨497, 33, 6, 8, 70⟩,
  ⟨497, 48, 6, 8, 70⟩,
  ⟨497, 64, 6, 6, 44⟩,
  ⟨497, 65, 6, 8, 70⟩,
  ⟨497, 80, 6, 8, 70⟩,
  ⟨497, 96, 6, 8, 68⟩,
  ⟨497, 97, 6, 8, 82⟩,
  ⟨497, 112, 6, 8, 82⟩,
  ⟨497, 128, 6, 6, 44⟩,
  ⟨497, 129, 6, 8, 70⟩,
  ⟨497, 144, 6, 8, 70⟩,
  ⟨497, 160, 6, 8, 68⟩,
  ⟨497, 161, 6, 8, 82⟩,
  ⟨497, 176, 6, 8, 82⟩,
  ⟨497, 192, 6, 8, 68⟩,
  ⟨497, 193, 6, 8, 82⟩,
  ⟨497, 208, 6, 8, 82⟩,
  ⟨497, 224, 4, 8, 80⟩,
  ⟨497, 225, 4, 8, 80⟩,
  ⟨497, 240, 4, 8, 80⟩,
  ⟨497, 256, 6, 6, 44⟩,
  ⟨497, 257, 6, 8, 70⟩,
  ⟨497, 272, 6, 8, 70⟩,
  ⟨497, 288, 6, 8, 68⟩,
  ⟨497, 289, 6, 8, 82⟩,
  ⟨497, 304, 6, 8, 82⟩,
  ⟨497, 320, 6, 8, 68⟩,
  ⟨497, 321, 6, 8, 82⟩,
  ⟨497, 336, 6, 8, 82⟩,
  ⟨497, 352, 4, 8, 80⟩,
  ⟨497, 353, 4, 8, 80⟩,
  ⟨497, 368, 4, 8, 80⟩,
  ⟨497, 384, 6, 8, 68⟩,
  ⟨497, 385, 6, 8, 82⟩,
  ⟨497, 400, 6, 8, 82⟩,
  ⟨497, 416, 4, 8, 80⟩,
  ⟨497, 417, 4, 8, 80⟩,
  ⟨497, 432, 4, 8, 80⟩,
  ⟨497, 448, 4, 8, 80⟩,
  ⟨497, 449, 4, 8, 80⟩,
  ⟨497, 464, 4, 8, 80⟩,
  ⟨497, 480, 4, 8, 72⟩]

theorem erdos1011PriceS10A4L5Range496Keys : erdos1011PriceS10A4L5Range496Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range496Domain 496 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range496Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range496Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range496 {R J : Nat}
    (hR : 496 ≤ R ∧ R < 498) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range496Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range496Keys erdos1011PriceS10A4L5Range496Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range496
