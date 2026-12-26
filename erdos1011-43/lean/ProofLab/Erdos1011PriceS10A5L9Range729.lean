import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range729Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range729Table : List Erdos1011PriceWitness := [
  ⟨729, 1, 6, 4, 42⟩,
  ⟨729, 8, 6, 6, 42⟩,
  ⟨729, 9, 6, 6, 66⟩,
  ⟨729, 16, 6, 6, 42⟩,
  ⟨729, 17, 6, 6, 66⟩,
  ⟨729, 64, 6, 6, 42⟩,
  ⟨729, 65, 6, 6, 66⟩,
  ⟨729, 72, 6, 6, 68⟩,
  ⟨729, 73, 6, 6, 80⟩,
  ⟨729, 80, 6, 6, 70⟩,
  ⟨729, 81, 6, 6, 84⟩,
  ⟨729, 128, 6, 6, 42⟩,
  ⟨729, 129, 6, 6, 68⟩,
  ⟨729, 136, 6, 6, 68⟩,
  ⟨729, 137, 6, 8, 82⟩,
  ⟨729, 144, 6, 6, 66⟩,
  ⟨729, 145, 6, 6, 82⟩,
  ⟨729, 512, 6, 8, 40⟩,
  ⟨729, 513, 6, 8, 66⟩,
  ⟨729, 520, 4, 8, 64⟩,
  ⟨729, 521, 4, 8, 74⟩,
  ⟨729, 528, 6, 8, 66⟩,
  ⟨729, 529, 4, 8, 78⟩,
  ⟨729, 576, 6, 8, 66⟩,
  ⟨729, 577, 4, 8, 78⟩,
  ⟨729, 584, 4, 8, 74⟩,
  ⟨729, 585, 4, 8, 76⟩,
  ⟨729, 592, 4, 8, 80⟩,
  ⟨729, 593, 4, 8, 84⟩,
  ⟨729, 640, 6, 8, 66⟩,
  ⟨729, 641, 4, 8, 80⟩,
  ⟨729, 648, 4, 8, 74⟩,
  ⟨729, 649, 4, 8, 80⟩,
  ⟨729, 656, 4, 8, 76⟩,
  ⟨729, 657, 4, 8, 82⟩,
  ⟨730, 2, 6, 4, 42⟩,
  ⟨730, 8, 6, 6, 42⟩,
  ⟨730, 10, 6, 6, 68⟩,
  ⟨730, 16, 6, 6, 42⟩,
  ⟨730, 18, 6, 6, 66⟩,
  ⟨730, 64, 6, 6, 42⟩,
  ⟨730, 66, 6, 6, 66⟩,
  ⟨730, 72, 6, 6, 66⟩,
  ⟨730, 74, 6, 6, 82⟩,
  ⟨730, 80, 6, 6, 70⟩,
  ⟨730, 82, 6, 6, 84⟩,
  ⟨730, 128, 6, 6, 42⟩,
  ⟨730, 130, 6, 6, 66⟩,
  ⟨730, 136, 6, 6, 68⟩,
  ⟨730, 138, 6, 8, 82⟩,
  ⟨730, 144, 6, 6, 68⟩,
  ⟨730, 146, 6, 6, 80⟩,
  ⟨730, 512, 6, 8, 40⟩,
  ⟨730, 514, 6, 8, 66⟩,
  ⟨730, 520, 6, 8, 66⟩,
  ⟨730, 522, 4, 8, 80⟩,
  ⟨730, 528, 6, 8, 66⟩,
  ⟨730, 530, 4, 8, 78⟩,
  ⟨730, 576, 6, 8, 66⟩,
  ⟨730, 578, 4, 8, 78⟩,
  ⟨730, 584, 4, 8, 76⟩,
  ⟨730, 586, 4, 8, 82⟩,
  ⟨730, 592, 4, 8, 80⟩,
  ⟨730, 594, 4, 8, 84⟩,
  ⟨730, 640, 4, 8, 64⟩,
  ⟨730, 642, 4, 8, 74⟩,
  ⟨730, 648, 4, 8, 74⟩,
  ⟨730, 650, 4, 8, 80⟩,
  ⟨730, 656, 4, 8, 74⟩,
  ⟨730, 658, 4, 8, 76⟩]

theorem erdos1011PriceS10A5L9Range729Keys : erdos1011PriceS10A5L9Range729Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range729Domain 729 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range729Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range729Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range729 {R J : Nat}
    (hR : 729 ≤ R ∧ R < 731) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range729Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range729Keys erdos1011PriceS10A5L9Range729Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range729
