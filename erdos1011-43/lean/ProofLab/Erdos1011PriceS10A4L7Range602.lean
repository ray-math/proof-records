import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range602Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range602Table : List Erdos1011PriceWitness := [
  ⟨602, 2, 8, 6, 40⟩,
  ⟨602, 8, 8, 8, 40⟩,
  ⟨602, 10, 8, 8, 64⟩,
  ⟨602, 16, 8, 8, 40⟩,
  ⟨602, 18, 8, 8, 64⟩,
  ⟨602, 64, 8, 6, 40⟩,
  ⟨602, 66, 8, 8, 64⟩,
  ⟨602, 72, 8, 8, 64⟩,
  ⟨602, 74, 8, 8, 72⟩,
  ⟨602, 80, 8, 8, 64⟩,
  ⟨602, 82, 8, 8, 72⟩,
  ⟨602, 512, 8, 8, 40⟩,
  ⟨602, 514, 8, 8, 64⟩,
  ⟨602, 520, 6, 8, 64⟩,
  ⟨602, 522, 6, 8, 70⟩,
  ⟨602, 528, 6, 8, 64⟩,
  ⟨602, 530, 6, 8, 70⟩,
  ⟨602, 576, 8, 8, 64⟩,
  ⟨602, 578, 8, 8, 72⟩,
  ⟨602, 584, 6, 8, 70⟩,
  ⟨602, 586, 6, 8, 64⟩,
  ⟨602, 592, 6, 8, 70⟩,
  ⟨602, 594, 6, 8, 64⟩,
  ⟨603, 1, 8, 8, 48⟩,
  ⟨603, 2, 8, 6, 48⟩,
  ⟨603, 8, 8, 6, 48⟩,
  ⟨603, 9, 6, 8, 78⟩,
  ⟨603, 10, 8, 8, 80⟩,
  ⟨603, 16, 8, 6, 48⟩,
  ⟨603, 17, 6, 8, 78⟩,
  ⟨603, 18, 8, 8, 80⟩,
  ⟨603, 64, 8, 6, 48⟩,
  ⟨603, 66, 8, 8, 80⟩,
  ⟨603, 72, 8, 8, 80⟩,
  ⟨603, 74, 6, 8, 96⟩,
  ⟨603, 80, 8, 8, 80⟩,
  ⟨603, 82, 6, 8, 96⟩,
  ⟨603, 512, 8, 8, 48⟩,
  ⟨603, 513, 6, 8, 72⟩,
  ⟨603, 514, 6, 8, 78⟩,
  ⟨603, 520, 6, 8, 78⟩,
  ⟨603, 521, 6, 8, 84⟩,
  ⟨603, 522, 6, 8, 90⟩,
  ⟨603, 528, 6, 8, 78⟩,
  ⟨603, 529, 6, 8, 84⟩,
  ⟨603, 530, 6, 8, 90⟩,
  ⟨603, 576, 6, 8, 78⟩,
  ⟨603, 578, 6, 8, 90⟩,
  ⟨603, 584, 6, 8, 90⟩,
  ⟨603, 586, 6, 8, 90⟩,
  ⟨603, 592, 6, 8, 90⟩,
  ⟨603, 594, 6, 8, 90⟩,
  ⟨604, 4, 8, 8, 40⟩,
  ⟨604, 8, 8, 8, 40⟩,
  ⟨604, 16, 8, 8, 40⟩,
  ⟨604, 20, 8, 8, 64⟩,
  ⟨604, 64, 8, 6, 40⟩,
  ⟨604, 68, 8, 8, 64⟩,
  ⟨604, 72, 8, 8, 64⟩,
  ⟨604, 80, 8, 8, 64⟩,
  ⟨604, 84, 8, 8, 72⟩,
  ⟨604, 512, 8, 8, 40⟩,
  ⟨604, 516, 8, 8, 64⟩,
  ⟨604, 520, 8, 8, 64⟩,
  ⟨604, 528, 8, 8, 64⟩,
  ⟨604, 532, 8, 8, 72⟩,
  ⟨604, 576, 8, 8, 64⟩,
  ⟨604, 580, 8, 8, 72⟩,
  ⟨604, 584, 6, 8, 72⟩,
  ⟨604, 592, 8, 8, 72⟩,
  ⟨604, 596, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range602Keys : erdos1011PriceS10A4L7Range602Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range602Domain 602 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range602Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range602Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range602 {R J : Nat}
    (hR : 602 ≤ R ∧ R < 605) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range602Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range602Keys erdos1011PriceS10A4L7Range602Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range602
