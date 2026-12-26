import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range913Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range913Table : List Erdos1011PriceWitness := [
  ⟨913, 1, 8, 8, 40⟩,
  ⟨913, 16, 8, 8, 40⟩,
  ⟨913, 128, 8, 8, 40⟩,
  ⟨913, 129, 8, 8, 64⟩,
  ⟨913, 144, 8, 8, 64⟩,
  ⟨913, 256, 8, 8, 40⟩,
  ⟨913, 257, 8, 8, 64⟩,
  ⟨913, 272, 8, 8, 64⟩,
  ⟨913, 384, 8, 8, 64⟩,
  ⟨913, 385, 8, 8, 72⟩,
  ⟨913, 400, 8, 8, 72⟩,
  ⟨913, 512, 8, 8, 40⟩,
  ⟨913, 513, 8, 8, 64⟩,
  ⟨913, 528, 8, 8, 64⟩,
  ⟨913, 640, 8, 8, 64⟩,
  ⟨913, 641, 8, 8, 72⟩,
  ⟨913, 656, 8, 8, 72⟩,
  ⟨913, 768, 8, 8, 64⟩,
  ⟨913, 769, 8, 8, 72⟩,
  ⟨913, 784, 8, 8, 72⟩,
  ⟨913, 896, 6, 8, 68⟩,
  ⟨913, 897, 6, 8, 60⟩,
  ⟨913, 912, 6, 8, 60⟩,
  ⟨914, 2, 8, 6, 40⟩,
  ⟨914, 16, 8, 6, 40⟩,
  ⟨914, 18, 8, 8, 64⟩,
  ⟨914, 128, 8, 8, 40⟩,
  ⟨914, 130, 8, 8, 64⟩,
  ⟨914, 144, 8, 8, 64⟩,
  ⟨914, 146, 8, 8, 72⟩,
  ⟨914, 256, 8, 8, 40⟩,
  ⟨914, 258, 8, 8, 64⟩,
  ⟨914, 272, 8, 8, 64⟩,
  ⟨914, 274, 8, 8, 72⟩,
  ⟨914, 384, 8, 8, 64⟩,
  ⟨914, 386, 8, 8, 72⟩,
  ⟨914, 400, 8, 8, 72⟩,
  ⟨914, 402, 8, 8, 64⟩,
  ⟨914, 512, 8, 8, 40⟩,
  ⟨914, 514, 8, 8, 64⟩,
  ⟨914, 528, 8, 8, 64⟩,
  ⟨914, 530, 8, 8, 72⟩,
  ⟨914, 640, 8, 8, 64⟩,
  ⟨914, 642, 8, 8, 72⟩,
  ⟨914, 656, 8, 8, 72⟩,
  ⟨914, 658, 8, 8, 64⟩,
  ⟨914, 768, 8, 8, 64⟩,
  ⟨914, 770, 8, 8, 72⟩,
  ⟨914, 784, 8, 8, 72⟩,
  ⟨914, 786, 8, 8, 64⟩,
  ⟨914, 896, 6, 8, 64⟩,
  ⟨914, 898, 4, 8, 58⟩,
  ⟨914, 912, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range913Keys : erdos1011PriceS10A4L5Range913Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range913Domain 913 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range913Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range913Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range913 {R J : Nat}
    (hR : 913 ≤ R ∧ R < 915) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range913Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range913Keys erdos1011PriceS10A4L5Range913Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range913
