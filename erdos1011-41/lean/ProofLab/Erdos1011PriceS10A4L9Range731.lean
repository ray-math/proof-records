import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range731Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range731Table : List Erdos1011PriceWitness := [
  ⟨731, 1, 6, 4, 44⟩,
  ⟨731, 2, 6, 4, 44⟩,
  ⟨731, 8, 6, 4, 44⟩,
  ⟨731, 9, 4, 6, 70⟩,
  ⟨731, 10, 4, 6, 72⟩,
  ⟨731, 16, 6, 4, 44⟩,
  ⟨731, 17, 4, 6, 70⟩,
  ⟨731, 18, 4, 6, 70⟩,
  ⟨731, 64, 6, 4, 44⟩,
  ⟨731, 65, 4, 6, 70⟩,
  ⟨731, 66, 4, 6, 70⟩,
  ⟨731, 72, 4, 6, 70⟩,
  ⟨731, 73, 4, 6, 82⟩,
  ⟨731, 74, 4, 6, 86⟩,
  ⟨731, 80, 4, 6, 72⟩,
  ⟨731, 81, 4, 6, 86⟩,
  ⟨731, 82, 4, 6, 86⟩,
  ⟨731, 128, 6, 4, 44⟩,
  ⟨731, 129, 4, 6, 72⟩,
  ⟨731, 130, 4, 6, 70⟩,
  ⟨731, 136, 4, 6, 70⟩,
  ⟨731, 137, 4, 6, 86⟩,
  ⟨731, 138, 4, 6, 86⟩,
  ⟨731, 144, 4, 6, 70⟩,
  ⟨731, 145, 4, 6, 86⟩,
  ⟨731, 146, 4, 6, 82⟩,
  ⟨731, 512, 4, 6, 44⟩,
  ⟨731, 513, 4, 6, 66⟩,
  ⟨731, 514, 4, 6, 66⟩,
  ⟨731, 520, 4, 6, 66⟩,
  ⟨731, 521, 4, 8, 80⟩,
  ⟨731, 522, 4, 8, 80⟩,
  ⟨731, 528, 4, 6, 66⟩,
  ⟨731, 529, 4, 8, 80⟩,
  ⟨731, 530, 4, 8, 80⟩,
  ⟨731, 576, 4, 6, 66⟩,
  ⟨731, 577, 4, 8, 80⟩,
  ⟨731, 578, 4, 8, 80⟩,
  ⟨731, 584, 4, 8, 80⟩,
  ⟨731, 585, 3, 8, 83⟩,
  ⟨731, 586, 3, 8, 85⟩,
  ⟨731, 592, 4, 8, 80⟩,
  ⟨731, 593, 3, 8, 85⟩,
  ⟨731, 594, 3, 8, 85⟩,
  ⟨731, 640, 4, 6, 66⟩,
  ⟨731, 641, 4, 8, 80⟩,
  ⟨731, 642, 4, 8, 80⟩,
  ⟨731, 648, 4, 8, 80⟩,
  ⟨731, 649, 3, 8, 85⟩,
  ⟨731, 650, 3, 8, 85⟩,
  ⟨731, 656, 4, 8, 80⟩,
  ⟨731, 657, 3, 8, 85⟩,
  ⟨731, 658, 3, 8, 83⟩]

theorem erdos1011PriceS10A4L9Range731Keys : erdos1011PriceS10A4L9Range731Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range731Domain 731 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range731Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range731Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range731 {R J : Nat}
    (hR : 731 ≤ R ∧ R < 732) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range731Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range731Keys erdos1011PriceS10A4L9Range731Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range731
