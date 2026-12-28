import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range913Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range913Table : List Erdos1011PriceWitness := [
  ⟨913, 1, 8, 6, 38⟩,
  ⟨913, 16, 8, 6, 38⟩,
  ⟨913, 17, 6, 6, 60⟩,
  ⟨913, 128, 6, 8, 40⟩,
  ⟨913, 129, 6, 8, 60⟩,
  ⟨913, 144, 6, 8, 60⟩,
  ⟨913, 145, 6, 8, 68⟩,
  ⟨913, 256, 6, 8, 40⟩,
  ⟨913, 257, 6, 8, 60⟩,
  ⟨913, 272, 6, 8, 60⟩,
  ⟨913, 273, 6, 8, 68⟩,
  ⟨913, 384, 6, 8, 56⟩,
  ⟨913, 385, 6, 8, 64⟩,
  ⟨913, 400, 6, 8, 64⟩,
  ⟨913, 401, 6, 8, 60⟩,
  ⟨913, 512, 6, 8, 40⟩,
  ⟨913, 513, 6, 8, 60⟩,
  ⟨913, 528, 6, 8, 60⟩,
  ⟨913, 529, 6, 8, 68⟩,
  ⟨913, 640, 6, 8, 56⟩,
  ⟨913, 641, 6, 8, 64⟩,
  ⟨913, 656, 6, 8, 64⟩,
  ⟨913, 657, 6, 8, 60⟩,
  ⟨913, 768, 6, 8, 56⟩,
  ⟨913, 769, 6, 8, 64⟩,
  ⟨913, 784, 6, 8, 64⟩,
  ⟨913, 785, 6, 8, 60⟩,
  ⟨913, 896, 4, 8, 56⟩,
  ⟨913, 897, 4, 8, 52⟩,
  ⟨913, 912, 4, 8, 52⟩,
  ⟨914, 2, 8, 6, 38⟩,
  ⟨914, 16, 8, 6, 38⟩,
  ⟨914, 18, 6, 6, 60⟩,
  ⟨914, 128, 6, 8, 40⟩,
  ⟨914, 130, 6, 8, 60⟩,
  ⟨914, 144, 6, 8, 60⟩,
  ⟨914, 146, 6, 8, 68⟩,
  ⟨914, 256, 6, 8, 40⟩,
  ⟨914, 258, 6, 8, 60⟩,
  ⟨914, 272, 6, 8, 60⟩,
  ⟨914, 274, 6, 8, 68⟩,
  ⟨914, 384, 6, 8, 56⟩,
  ⟨914, 386, 6, 8, 64⟩,
  ⟨914, 400, 6, 8, 64⟩,
  ⟨914, 402, 6, 8, 60⟩,
  ⟨914, 512, 6, 8, 40⟩,
  ⟨914, 514, 6, 8, 60⟩,
  ⟨914, 528, 6, 8, 60⟩,
  ⟨914, 530, 6, 8, 68⟩,
  ⟨914, 640, 6, 8, 56⟩,
  ⟨914, 642, 6, 8, 64⟩,
  ⟨914, 656, 6, 8, 64⟩,
  ⟨914, 658, 6, 8, 60⟩,
  ⟨914, 768, 6, 8, 56⟩,
  ⟨914, 770, 6, 8, 64⟩,
  ⟨914, 784, 6, 8, 64⟩,
  ⟨914, 786, 6, 8, 60⟩,
  ⟨914, 896, 4, 8, 56⟩,
  ⟨914, 898, 4, 8, 52⟩,
  ⟨914, 912, 4, 8, 52⟩]

theorem erdos1011PriceS10A4L7Range913Keys : erdos1011PriceS10A4L7Range913Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range913Domain 913 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range913Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range913Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range913 {R J : Nat}
    (hR : 913 ≤ R ∧ R < 915) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range913Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range913Keys erdos1011PriceS10A4L7Range913Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range913
