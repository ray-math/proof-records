import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range415Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range415Table : List Erdos1011PriceWitness := [
  ⟨415, 1, 4, 2, 28⟩,
  ⟨415, 2, 4, 4, 28⟩,
  ⟨415, 4, 4, 4, 28⟩,
  ⟨415, 5, 3, 5, 50⟩,
  ⟨415, 8, 4, 4, 28⟩,
  ⟨415, 9, 3, 5, 50⟩,
  ⟨415, 10, 3, 5, 50⟩,
  ⟨415, 16, 4, 2, 28⟩,
  ⟨415, 17, 3, 4, 48⟩,
  ⟨415, 18, 3, 5, 50⟩,
  ⟨415, 20, 3, 5, 50⟩,
  ⟨415, 21, 3, 5, 62⟩,
  ⟨415, 128, 4, 4, 28⟩,
  ⟨415, 129, 3, 5, 50⟩,
  ⟨415, 130, 3, 5, 50⟩,
  ⟨415, 132, 3, 5, 50⟩,
  ⟨415, 133, 3, 6, 63⟩,
  ⟨415, 136, 3, 5, 50⟩,
  ⟨415, 137, 3, 6, 63⟩,
  ⟨415, 138, 3, 6, 64⟩,
  ⟨415, 144, 3, 5, 50⟩,
  ⟨415, 145, 3, 5, 62⟩,
  ⟨415, 146, 3, 6, 63⟩,
  ⟨415, 148, 3, 6, 63⟩,
  ⟨415, 149, 3, 6, 72⟩,
  ⟨415, 256, 4, 4, 28⟩,
  ⟨415, 257, 3, 5, 50⟩,
  ⟨415, 258, 3, 5, 50⟩,
  ⟨415, 260, 3, 5, 50⟩,
  ⟨415, 261, 3, 6, 63⟩,
  ⟨415, 264, 3, 5, 50⟩,
  ⟨415, 265, 3, 6, 63⟩,
  ⟨415, 266, 3, 6, 64⟩,
  ⟨415, 272, 3, 5, 50⟩,
  ⟨415, 273, 3, 5, 62⟩,
  ⟨415, 274, 3, 6, 63⟩,
  ⟨415, 276, 3, 6, 63⟩,
  ⟨415, 277, 3, 6, 72⟩,
  ⟨415, 384, 3, 5, 50⟩,
  ⟨415, 385, 3, 6, 63⟩,
  ⟨415, 386, 2, 6, 64⟩,
  ⟨415, 388, 3, 6, 64⟩,
  ⟨415, 389, 2, 8, 72⟩,
  ⟨415, 392, 2, 6, 64⟩,
  ⟨415, 393, 2, 8, 70⟩,
  ⟨415, 394, 2, 8, 68⟩,
  ⟨415, 400, 3, 6, 63⟩,
  ⟨415, 401, 2, 6, 70⟩,
  ⟨415, 402, 2, 8, 70⟩,
  ⟨415, 404, 2, 8, 72⟩,
  ⟨416, 32, 8, 6, 22⟩,
  ⟨416, 128, 8, 8, 24⟩,
  ⟨416, 160, 8, 8, 32⟩,
  ⟨416, 256, 8, 8, 24⟩,
  ⟨416, 288, 8, 8, 32⟩,
  ⟨416, 384, 6, 8, 28⟩,
  ⟨416, 416, 0, 8, 24⟩,
  ⟨417, 1, 8, 4, 30⟩,
  ⟨417, 32, 8, 4, 30⟩,
  ⟨417, 33, 8, 6, 44⟩,
  ⟨417, 128, 6, 8, 32⟩,
  ⟨417, 129, 6, 8, 46⟩,
  ⟨417, 160, 6, 8, 46⟩,
  ⟨417, 161, 6, 8, 48⟩,
  ⟨417, 256, 6, 8, 32⟩,
  ⟨417, 257, 6, 8, 46⟩,
  ⟨417, 288, 6, 8, 46⟩,
  ⟨417, 289, 6, 8, 48⟩,
  ⟨417, 384, 4, 8, 36⟩,
  ⟨417, 385, 4, 8, 38⟩,
  ⟨417, 416, 4, 8, 38⟩,
  ⟨417, 417, 0, 8, 32⟩]

theorem erdos1011PriceS9A4L7Range415Keys : erdos1011PriceS9A4L7Range415Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range415Domain 415 3 := by decide +kernel

theorem erdos1011PriceS9A4L7Range415Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range415Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range415 {R J : Nat}
    (hR : 415 ≤ R ∧ R < 418) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range415Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range415Keys erdos1011PriceS9A4L7Range415Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range415
