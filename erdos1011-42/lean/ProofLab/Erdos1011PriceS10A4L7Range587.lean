import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range587Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range587Table : List Erdos1011PriceWitness := [
  ⟨587, 1, 8, 8, 40⟩,
  ⟨587, 2, 8, 8, 40⟩,
  ⟨587, 8, 8, 6, 40⟩,
  ⟨587, 9, 8, 8, 64⟩,
  ⟨587, 10, 8, 8, 64⟩,
  ⟨587, 64, 8, 8, 40⟩,
  ⟨587, 66, 8, 8, 64⟩,
  ⟨587, 72, 8, 8, 64⟩,
  ⟨587, 74, 8, 8, 72⟩,
  ⟨587, 512, 8, 8, 40⟩,
  ⟨587, 513, 8, 8, 64⟩,
  ⟨587, 514, 8, 8, 64⟩,
  ⟨587, 520, 8, 8, 64⟩,
  ⟨587, 521, 6, 8, 72⟩,
  ⟨587, 522, 8, 8, 72⟩,
  ⟨587, 576, 8, 8, 64⟩,
  ⟨587, 578, 8, 8, 72⟩,
  ⟨587, 584, 8, 8, 72⟩,
  ⟨587, 586, 8, 8, 64⟩,
  ⟨588, 4, 8, 8, 32⟩,
  ⟨588, 8, 8, 8, 32⟩,
  ⟨588, 64, 8, 8, 32⟩,
  ⟨588, 68, 8, 8, 48⟩,
  ⟨588, 72, 8, 8, 48⟩,
  ⟨588, 512, 8, 8, 32⟩,
  ⟨588, 516, 8, 8, 48⟩,
  ⟨588, 520, 8, 8, 48⟩,
  ⟨588, 576, 8, 8, 48⟩,
  ⟨588, 580, 8, 8, 48⟩,
  ⟨588, 584, 8, 8, 48⟩,
  ⟨589, 1, 8, 8, 40⟩,
  ⟨589, 4, 8, 8, 40⟩,
  ⟨589, 5, 8, 8, 64⟩,
  ⟨589, 8, 8, 8, 40⟩,
  ⟨589, 9, 8, 8, 64⟩,
  ⟨589, 64, 8, 8, 40⟩,
  ⟨589, 68, 8, 8, 64⟩,
  ⟨589, 72, 8, 8, 64⟩,
  ⟨589, 512, 8, 8, 40⟩,
  ⟨589, 513, 8, 8, 64⟩,
  ⟨589, 516, 8, 8, 64⟩,
  ⟨589, 517, 8, 8, 72⟩,
  ⟨589, 520, 8, 8, 64⟩,
  ⟨589, 521, 6, 8, 72⟩,
  ⟨589, 576, 8, 8, 64⟩,
  ⟨589, 580, 6, 8, 72⟩,
  ⟨589, 584, 6, 8, 68⟩,
  ⟨590, 2, 8, 8, 40⟩,
  ⟨590, 4, 8, 8, 40⟩,
  ⟨590, 8, 8, 8, 40⟩,
  ⟨590, 10, 8, 8, 64⟩,
  ⟨590, 64, 8, 6, 40⟩,
  ⟨590, 66, 8, 8, 64⟩,
  ⟨590, 68, 8, 8, 64⟩,
  ⟨590, 72, 8, 8, 64⟩,
  ⟨590, 74, 8, 8, 72⟩,
  ⟨590, 512, 8, 8, 40⟩,
  ⟨590, 514, 8, 8, 64⟩,
  ⟨590, 516, 8, 8, 64⟩,
  ⟨590, 520, 8, 8, 64⟩,
  ⟨590, 522, 8, 8, 72⟩,
  ⟨590, 576, 8, 8, 64⟩,
  ⟨590, 578, 8, 8, 72⟩,
  ⟨590, 580, 6, 8, 72⟩,
  ⟨590, 584, 8, 8, 72⟩,
  ⟨590, 586, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range587Keys : erdos1011PriceS10A4L7Range587Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range587Domain 587 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range587Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range587Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range587 {R J : Nat}
    (hR : 587 ≤ R ∧ R < 591) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range587Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range587Keys erdos1011PriceS10A4L7Range587Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range587
