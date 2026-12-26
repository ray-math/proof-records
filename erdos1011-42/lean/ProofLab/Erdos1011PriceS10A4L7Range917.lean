import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range917Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range917Table : List Erdos1011PriceWitness := [
  ⟨917, 1, 8, 4, 46⟩,
  ⟨917, 4, 8, 4, 44⟩,
  ⟨917, 5, 6, 4, 72⟩,
  ⟨917, 16, 8, 4, 46⟩,
  ⟨917, 17, 6, 4, 72⟩,
  ⟨917, 20, 6, 4, 72⟩,
  ⟨917, 21, 6, 6, 84⟩,
  ⟨917, 128, 6, 8, 46⟩,
  ⟨917, 129, 6, 8, 72⟩,
  ⟨917, 132, 6, 6, 72⟩,
  ⟨917, 133, 6, 8, 86⟩,
  ⟨917, 144, 6, 8, 72⟩,
  ⟨917, 145, 6, 8, 86⟩,
  ⟨917, 148, 6, 8, 86⟩,
  ⟨917, 149, 6, 8, 88⟩,
  ⟨917, 256, 6, 8, 46⟩,
  ⟨917, 257, 6, 8, 72⟩,
  ⟨917, 260, 6, 6, 72⟩,
  ⟨917, 261, 6, 8, 86⟩,
  ⟨917, 272, 6, 8, 72⟩,
  ⟨917, 273, 6, 8, 86⟩,
  ⟨917, 276, 6, 8, 86⟩,
  ⟨917, 277, 6, 8, 88⟩,
  ⟨917, 384, 6, 8, 68⟩,
  ⟨917, 385, 4, 8, 80⟩,
  ⟨917, 388, 4, 8, 82⟩,
  ⟨917, 389, 4, 8, 84⟩,
  ⟨917, 400, 4, 8, 80⟩,
  ⟨917, 401, 4, 8, 82⟩,
  ⟨917, 404, 4, 8, 84⟩,
  ⟨917, 512, 6, 8, 46⟩,
  ⟨917, 513, 6, 8, 72⟩,
  ⟨917, 516, 6, 6, 72⟩,
  ⟨917, 517, 6, 8, 86⟩,
  ⟨917, 528, 6, 8, 72⟩,
  ⟨917, 529, 6, 8, 86⟩,
  ⟨917, 532, 6, 8, 86⟩,
  ⟨917, 533, 6, 8, 88⟩,
  ⟨917, 640, 6, 8, 68⟩,
  ⟨917, 641, 4, 8, 80⟩,
  ⟨917, 644, 4, 8, 82⟩,
  ⟨917, 645, 4, 8, 84⟩,
  ⟨917, 656, 4, 8, 80⟩,
  ⟨917, 657, 4, 8, 82⟩,
  ⟨917, 660, 4, 8, 84⟩,
  ⟨917, 768, 6, 8, 68⟩,
  ⟨917, 769, 4, 8, 80⟩,
  ⟨917, 772, 4, 8, 82⟩,
  ⟨917, 773, 4, 8, 84⟩,
  ⟨917, 784, 4, 8, 80⟩,
  ⟨917, 785, 4, 8, 82⟩,
  ⟨917, 788, 4, 8, 84⟩,
  ⟨917, 896, 3, 8, 63⟩,
  ⟨917, 897, 2, 8, 62⟩,
  ⟨917, 900, 2, 8, 64⟩,
  ⟨917, 912, 2, 8, 62⟩]

theorem erdos1011PriceS10A4L7Range917Keys : erdos1011PriceS10A4L7Range917Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range917Domain 917 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range917Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range917Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range917 {R J : Nat}
    (hR : 917 ≤ R ∧ R < 918) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range917Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range917Keys erdos1011PriceS10A4L7Range917Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range917
