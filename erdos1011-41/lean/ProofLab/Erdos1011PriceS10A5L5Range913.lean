import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range913Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range913Table : List Erdos1011PriceWitness := [
  ⟨913, 1, 8, 8, 46⟩,
  ⟨913, 16, 8, 8, 46⟩,
  ⟨913, 128, 8, 8, 46⟩,
  ⟨913, 129, 8, 10, 72⟩,
  ⟨913, 144, 8, 10, 72⟩,
  ⟨913, 256, 8, 8, 46⟩,
  ⟨913, 257, 8, 10, 72⟩,
  ⟨913, 272, 8, 10, 72⟩,
  ⟨913, 384, 8, 10, 70⟩,
  ⟨913, 385, 8, 10, 80⟩,
  ⟨913, 400, 8, 10, 80⟩,
  ⟨913, 512, 8, 8, 46⟩,
  ⟨913, 513, 8, 10, 72⟩,
  ⟨913, 528, 8, 10, 72⟩,
  ⟨913, 640, 8, 10, 70⟩,
  ⟨913, 641, 8, 10, 80⟩,
  ⟨913, 656, 8, 10, 80⟩,
  ⟨913, 768, 8, 10, 70⟩,
  ⟨913, 769, 8, 10, 80⟩,
  ⟨913, 784, 8, 10, 80⟩,
  ⟨913, 896, 6, 10, 74⟩,
  ⟨913, 897, 6, 10, 68⟩,
  ⟨913, 912, 6, 10, 68⟩,
  ⟨914, 2, 10, 6, 48⟩,
  ⟨914, 16, 10, 6, 48⟩,
  ⟨914, 18, 8, 8, 76⟩,
  ⟨914, 128, 8, 10, 50⟩,
  ⟨914, 130, 8, 10, 76⟩,
  ⟨914, 144, 8, 10, 76⟩,
  ⟨914, 146, 8, 10, 86⟩,
  ⟨914, 256, 8, 10, 50⟩,
  ⟨914, 258, 8, 10, 76⟩,
  ⟨914, 272, 8, 10, 76⟩,
  ⟨914, 274, 8, 10, 86⟩,
  ⟨914, 384, 8, 10, 72⟩,
  ⟨914, 386, 8, 10, 82⟩,
  ⟨914, 400, 8, 10, 82⟩,
  ⟨914, 402, 8, 10, 76⟩,
  ⟨914, 512, 8, 10, 50⟩,
  ⟨914, 514, 8, 10, 76⟩,
  ⟨914, 528, 8, 10, 76⟩,
  ⟨914, 530, 8, 10, 86⟩,
  ⟨914, 640, 8, 10, 72⟩,
  ⟨914, 642, 8, 10, 82⟩,
  ⟨914, 656, 8, 10, 82⟩,
  ⟨914, 658, 8, 10, 76⟩,
  ⟨914, 768, 8, 10, 72⟩,
  ⟨914, 770, 8, 10, 82⟩,
  ⟨914, 784, 8, 10, 82⟩,
  ⟨914, 786, 8, 10, 76⟩,
  ⟨914, 896, 6, 10, 70⟩,
  ⟨914, 898, 4, 10, 66⟩,
  ⟨914, 912, 4, 10, 66⟩,
  ⟨914, 914, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L5Range913Keys : erdos1011PriceS10A5L5Range913Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range913Domain 913 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range913Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range913Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range913 {R J : Nat}
    (hR : 913 ≤ R ∧ R < 915) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range913Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range913Keys erdos1011PriceS10A5L5Range913Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range913
