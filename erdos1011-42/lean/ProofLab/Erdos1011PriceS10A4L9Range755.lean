import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range755Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range755Table : List Erdos1011PriceWitness := [
  ⟨755, 1, 6, 4, 40⟩,
  ⟨755, 2, 6, 4, 42⟩,
  ⟨755, 16, 6, 4, 42⟩,
  ⟨755, 17, 4, 4, 66⟩,
  ⟨755, 18, 4, 6, 64⟩,
  ⟨755, 32, 4, 6, 42⟩,
  ⟨755, 33, 4, 6, 64⟩,
  ⟨755, 34, 4, 6, 64⟩,
  ⟨755, 64, 4, 6, 42⟩,
  ⟨755, 65, 4, 6, 64⟩,
  ⟨755, 66, 4, 6, 64⟩,
  ⟨755, 80, 4, 6, 64⟩,
  ⟨755, 81, 4, 6, 80⟩,
  ⟨755, 82, 4, 6, 80⟩,
  ⟨755, 128, 6, 4, 40⟩,
  ⟨755, 129, 4, 4, 68⟩,
  ⟨755, 130, 4, 4, 66⟩,
  ⟨755, 144, 4, 4, 66⟩,
  ⟨755, 145, 4, 6, 82⟩,
  ⟨755, 146, 4, 6, 78⟩,
  ⟨755, 160, 4, 6, 64⟩,
  ⟨755, 161, 4, 6, 82⟩,
  ⟨755, 162, 4, 6, 80⟩,
  ⟨755, 512, 4, 6, 42⟩,
  ⟨755, 513, 4, 6, 64⟩,
  ⟨755, 514, 4, 6, 64⟩,
  ⟨755, 528, 4, 6, 64⟩,
  ⟨755, 529, 4, 6, 80⟩,
  ⟨755, 530, 4, 6, 80⟩,
  ⟨755, 544, 4, 6, 64⟩,
  ⟨755, 545, 4, 8, 80⟩,
  ⟨755, 546, 4, 8, 78⟩,
  ⟨755, 576, 4, 6, 64⟩,
  ⟨755, 577, 4, 8, 80⟩,
  ⟨755, 578, 3, 8, 78⟩,
  ⟨755, 592, 4, 8, 78⟩,
  ⟨755, 593, 3, 8, 86⟩,
  ⟨755, 594, 3, 8, 81⟩,
  ⟨755, 640, 4, 6, 64⟩,
  ⟨755, 641, 4, 6, 82⟩,
  ⟨755, 642, 4, 6, 80⟩,
  ⟨755, 656, 4, 6, 80⟩,
  ⟨755, 657, 4, 8, 90⟩,
  ⟨755, 658, 3, 8, 88⟩,
  ⟨755, 672, 4, 8, 80⟩,
  ⟨755, 673, 4, 8, 88⟩,
  ⟨755, 674, 3, 8, 86⟩,
  ⟨756, 4, 6, 4, 40⟩,
  ⟨756, 16, 6, 4, 42⟩,
  ⟨756, 20, 6, 6, 66⟩,
  ⟨756, 32, 6, 6, 42⟩,
  ⟨756, 36, 6, 6, 66⟩,
  ⟨756, 64, 6, 6, 42⟩,
  ⟨756, 68, 6, 6, 66⟩,
  ⟨756, 80, 6, 6, 68⟩,
  ⟨756, 84, 6, 8, 82⟩,
  ⟨756, 128, 6, 6, 42⟩,
  ⟨756, 132, 6, 6, 66⟩,
  ⟨756, 144, 6, 6, 66⟩,
  ⟨756, 148, 6, 6, 80⟩,
  ⟨756, 160, 6, 8, 68⟩,
  ⟨756, 164, 6, 8, 82⟩,
  ⟨756, 512, 6, 6, 42⟩,
  ⟨756, 516, 6, 6, 66⟩,
  ⟨756, 528, 6, 6, 68⟩,
  ⟨756, 532, 6, 8, 82⟩,
  ⟨756, 544, 4, 8, 66⟩,
  ⟨756, 548, 4, 8, 78⟩,
  ⟨756, 576, 4, 8, 66⟩,
  ⟨756, 580, 4, 8, 78⟩,
  ⟨756, 592, 4, 8, 76⟩,
  ⟨756, 596, 4, 8, 80⟩,
  ⟨756, 640, 6, 8, 68⟩,
  ⟨756, 644, 6, 8, 82⟩,
  ⟨756, 656, 6, 8, 82⟩,
  ⟨756, 660, 6, 8, 84⟩,
  ⟨756, 672, 4, 8, 74⟩,
  ⟨756, 676, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L9Range755Keys : erdos1011PriceS10A4L9Range755Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range755Domain 755 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range755Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range755Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range755 {R J : Nat}
    (hR : 755 ≤ R ∧ R < 757) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range755Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range755Keys erdos1011PriceS10A4L9Range755Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range755
