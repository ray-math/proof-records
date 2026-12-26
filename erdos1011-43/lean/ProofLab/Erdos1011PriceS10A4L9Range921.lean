import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range921Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range921Table : List Erdos1011PriceWitness := [
  ⟨921, 1, 6, 6, 36⟩,
  ⟨921, 8, 6, 6, 36⟩,
  ⟨921, 9, 6, 6, 60⟩,
  ⟨921, 16, 6, 6, 36⟩,
  ⟨921, 17, 6, 6, 62⟩,
  ⟨921, 128, 6, 6, 36⟩,
  ⟨921, 129, 6, 6, 62⟩,
  ⟨921, 136, 6, 6, 62⟩,
  ⟨921, 137, 6, 6, 78⟩,
  ⟨921, 144, 6, 6, 60⟩,
  ⟨921, 145, 6, 6, 78⟩,
  ⟨921, 256, 6, 6, 36⟩,
  ⟨921, 264, 6, 6, 64⟩,
  ⟨921, 272, 6, 6, 64⟩,
  ⟨921, 512, 6, 6, 36⟩,
  ⟨921, 513, 6, 6, 64⟩,
  ⟨921, 520, 6, 6, 64⟩,
  ⟨921, 521, 4, 8, 76⟩,
  ⟨921, 528, 6, 6, 64⟩,
  ⟨921, 529, 4, 8, 76⟩,
  ⟨921, 640, 6, 6, 64⟩,
  ⟨921, 641, 4, 8, 76⟩,
  ⟨921, 648, 4, 8, 76⟩,
  ⟨921, 649, 4, 8, 76⟩,
  ⟨921, 656, 4, 8, 76⟩,
  ⟨921, 657, 4, 8, 76⟩,
  ⟨921, 768, 4, 8, 64⟩,
  ⟨921, 776, 4, 8, 72⟩,
  ⟨921, 784, 4, 8, 72⟩,
  ⟨922, 2, 6, 4, 42⟩,
  ⟨922, 8, 6, 6, 44⟩,
  ⟨922, 10, 6, 6, 68⟩,
  ⟨922, 16, 6, 6, 44⟩,
  ⟨922, 18, 6, 6, 68⟩,
  ⟨922, 128, 6, 6, 44⟩,
  ⟨922, 130, 6, 6, 68⟩,
  ⟨922, 136, 6, 6, 70⟩,
  ⟨922, 138, 6, 6, 84⟩,
  ⟨922, 144, 6, 8, 68⟩,
  ⟨922, 146, 6, 6, 82⟩,
  ⟨922, 256, 6, 6, 44⟩,
  ⟨922, 258, 6, 6, 68⟩,
  ⟨922, 264, 6, 6, 68⟩,
  ⟨922, 266, 6, 6, 84⟩,
  ⟨922, 272, 6, 6, 70⟩,
  ⟨922, 274, 6, 6, 84⟩,
  ⟨922, 512, 6, 8, 42⟩,
  ⟨922, 514, 6, 6, 68⟩,
  ⟨922, 520, 6, 8, 68⟩,
  ⟨922, 522, 6, 8, 82⟩,
  ⟨922, 528, 4, 8, 66⟩,
  ⟨922, 530, 4, 8, 78⟩,
  ⟨922, 640, 4, 8, 66⟩,
  ⟨922, 642, 4, 8, 78⟩,
  ⟨922, 648, 4, 8, 74⟩,
  ⟨922, 650, 4, 8, 78⟩,
  ⟨922, 656, 4, 8, 68⟩,
  ⟨922, 658, 4, 8, 72⟩,
  ⟨922, 768, 6, 8, 68⟩,
  ⟨922, 770, 6, 8, 82⟩,
  ⟨922, 776, 4, 8, 80⟩,
  ⟨922, 778, 4, 8, 84⟩,
  ⟨922, 784, 4, 8, 74⟩,
  ⟨922, 786, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L9Range921Keys : erdos1011PriceS10A4L9Range921Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range921Domain 921 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range921Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range921Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range921 {R J : Nat}
    (hR : 921 ≤ R ∧ R < 923) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range921Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range921Keys erdos1011PriceS10A4L9Range921Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range921
