import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range926Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range926Table : List Erdos1011PriceWitness := [
  ⟨926, 2, 6, 4, 40⟩,
  ⟨926, 4, 4, 6, 42⟩,
  ⟨926, 8, 4, 6, 42⟩,
  ⟨926, 10, 4, 6, 64⟩,
  ⟨926, 16, 6, 4, 42⟩,
  ⟨926, 18, 4, 4, 66⟩,
  ⟨926, 20, 4, 6, 64⟩,
  ⟨926, 128, 6, 4, 42⟩,
  ⟨926, 130, 4, 4, 66⟩,
  ⟨926, 132, 4, 6, 64⟩,
  ⟨926, 136, 4, 6, 64⟩,
  ⟨926, 138, 4, 6, 80⟩,
  ⟨926, 144, 4, 6, 64⟩,
  ⟨926, 146, 4, 6, 78⟩,
  ⟨926, 148, 4, 6, 80⟩,
  ⟨926, 256, 6, 4, 40⟩,
  ⟨926, 258, 4, 4, 68⟩,
  ⟨926, 260, 4, 6, 64⟩,
  ⟨926, 264, 4, 6, 64⟩,
  ⟨926, 266, 4, 6, 82⟩,
  ⟨926, 272, 4, 4, 66⟩,
  ⟨926, 274, 4, 6, 82⟩,
  ⟨926, 276, 4, 6, 80⟩,
  ⟨926, 512, 4, 6, 42⟩,
  ⟨926, 514, 4, 6, 64⟩,
  ⟨926, 516, 4, 6, 64⟩,
  ⟨926, 520, 4, 6, 64⟩,
  ⟨926, 522, 4, 8, 80⟩,
  ⟨926, 528, 4, 6, 64⟩,
  ⟨926, 530, 4, 6, 80⟩,
  ⟨926, 532, 4, 8, 78⟩,
  ⟨926, 640, 4, 6, 64⟩,
  ⟨926, 642, 4, 6, 80⟩,
  ⟨926, 644, 3, 8, 78⟩,
  ⟨926, 648, 4, 8, 78⟩,
  ⟨926, 650, 3, 8, 86⟩,
  ⟨926, 656, 4, 6, 80⟩,
  ⟨926, 658, 3, 8, 88⟩,
  ⟨926, 660, 3, 8, 81⟩,
  ⟨926, 768, 4, 6, 64⟩,
  ⟨926, 770, 4, 6, 82⟩,
  ⟨926, 772, 4, 8, 80⟩,
  ⟨926, 776, 4, 8, 80⟩,
  ⟨926, 778, 4, 8, 88⟩,
  ⟨926, 784, 4, 6, 80⟩,
  ⟨926, 786, 4, 8, 90⟩,
  ⟨926, 788, 3, 8, 86⟩]

theorem erdos1011PriceS10A4L9Range926Keys : erdos1011PriceS10A4L9Range926Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range926Domain 926 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range926Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range926Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range926 {R J : Nat}
    (hR : 926 ≤ R ∧ R < 927) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range926Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range926Keys erdos1011PriceS10A4L9Range926Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range926
