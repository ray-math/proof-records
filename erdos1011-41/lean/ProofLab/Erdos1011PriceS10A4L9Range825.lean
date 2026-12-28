import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range825Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range825Table : List Erdos1011PriceWitness := [
  ⟨825, 1, 6, 6, 36⟩,
  ⟨825, 8, 6, 6, 36⟩,
  ⟨825, 9, 6, 6, 60⟩,
  ⟨825, 16, 6, 6, 36⟩,
  ⟨825, 17, 6, 6, 64⟩,
  ⟨825, 32, 6, 6, 36⟩,
  ⟨825, 33, 6, 6, 62⟩,
  ⟨825, 40, 6, 6, 62⟩,
  ⟨825, 41, 6, 6, 78⟩,
  ⟨825, 256, 6, 6, 36⟩,
  ⟨825, 264, 6, 6, 62⟩,
  ⟨825, 272, 6, 6, 64⟩,
  ⟨825, 288, 6, 6, 60⟩,
  ⟨825, 296, 6, 6, 78⟩,
  ⟨825, 512, 6, 6, 36⟩,
  ⟨825, 513, 6, 6, 64⟩,
  ⟨825, 520, 6, 6, 64⟩,
  ⟨825, 521, 4, 8, 76⟩,
  ⟨825, 528, 4, 8, 64⟩,
  ⟨825, 529, 4, 8, 72⟩,
  ⟨825, 544, 6, 6, 64⟩,
  ⟨825, 545, 4, 8, 76⟩,
  ⟨825, 552, 4, 8, 76⟩,
  ⟨825, 553, 4, 8, 76⟩,
  ⟨825, 768, 6, 6, 64⟩,
  ⟨825, 776, 4, 8, 76⟩,
  ⟨825, 784, 4, 8, 72⟩,
  ⟨825, 800, 4, 8, 76⟩,
  ⟨825, 808, 4, 8, 76⟩,
  ⟨826, 2, 6, 4, 44⟩,
  ⟨826, 8, 6, 6, 46⟩,
  ⟨826, 10, 6, 6, 70⟩,
  ⟨826, 16, 6, 8, 44⟩,
  ⟨826, 18, 6, 6, 70⟩,
  ⟨826, 32, 6, 6, 46⟩,
  ⟨826, 34, 6, 6, 70⟩,
  ⟨826, 40, 6, 6, 72⟩,
  ⟨826, 42, 6, 6, 86⟩,
  ⟨826, 256, 6, 4, 46⟩,
  ⟨826, 258, 6, 4, 70⟩,
  ⟨826, 264, 6, 6, 70⟩,
  ⟨826, 266, 6, 6, 84⟩,
  ⟨826, 272, 6, 8, 70⟩,
  ⟨826, 274, 6, 8, 84⟩,
  ⟨826, 288, 6, 6, 70⟩,
  ⟨826, 290, 6, 6, 82⟩,
  ⟨826, 296, 6, 6, 84⟩,
  ⟨826, 298, 6, 8, 88⟩,
  ⟨826, 512, 6, 8, 44⟩,
  ⟨826, 514, 6, 6, 70⟩,
  ⟨826, 520, 6, 8, 70⟩,
  ⟨826, 522, 6, 8, 84⟩,
  ⟨826, 528, 4, 8, 64⟩,
  ⟨826, 530, 4, 8, 76⟩,
  ⟨826, 544, 6, 8, 68⟩,
  ⟨826, 546, 6, 8, 82⟩,
  ⟨826, 552, 4, 8, 80⟩,
  ⟨826, 554, 4, 8, 84⟩,
  ⟨826, 768, 6, 8, 70⟩,
  ⟨826, 770, 6, 8, 84⟩,
  ⟨826, 776, 6, 8, 84⟩,
  ⟨826, 778, 6, 8, 86⟩,
  ⟨826, 784, 4, 8, 74⟩,
  ⟨826, 786, 4, 8, 78⟩,
  ⟨826, 800, 4, 8, 82⟩,
  ⟨826, 802, 6, 8, 84⟩,
  ⟨826, 808, 4, 8, 82⟩]

theorem erdos1011PriceS10A4L9Range825Keys : erdos1011PriceS10A4L9Range825Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range825Domain 825 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range825Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range825Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range825 {R J : Nat}
    (hR : 825 ≤ R ∧ R < 827) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range825Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range825Keys erdos1011PriceS10A4L9Range825Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range825
