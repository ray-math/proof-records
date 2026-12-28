import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range715Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range715Table : List Erdos1011PriceWitness := [
  ⟨715, 1, 6, 8, 48⟩,
  ⟨715, 2, 8, 6, 46⟩,
  ⟨715, 8, 8, 4, 46⟩,
  ⟨715, 9, 6, 8, 74⟩,
  ⟨715, 10, 6, 6, 76⟩,
  ⟨715, 64, 8, 6, 48⟩,
  ⟨715, 66, 6, 6, 76⟩,
  ⟨715, 72, 6, 6, 74⟩,
  ⟨715, 74, 6, 8, 90⟩,
  ⟨715, 128, 6, 8, 48⟩,
  ⟨715, 129, 6, 8, 70⟩,
  ⟨715, 130, 6, 8, 74⟩,
  ⟨715, 136, 6, 8, 74⟩,
  ⟨715, 137, 6, 8, 84⟩,
  ⟨715, 138, 6, 8, 88⟩,
  ⟨715, 192, 6, 8, 72⟩,
  ⟨715, 194, 6, 8, 86⟩,
  ⟨715, 200, 6, 8, 86⟩,
  ⟨715, 202, 6, 8, 88⟩,
  ⟨715, 512, 6, 8, 48⟩,
  ⟨715, 513, 6, 8, 70⟩,
  ⟨715, 514, 6, 8, 74⟩,
  ⟨715, 520, 6, 8, 74⟩,
  ⟨715, 521, 6, 8, 84⟩,
  ⟨715, 522, 6, 8, 88⟩,
  ⟨715, 576, 6, 8, 72⟩,
  ⟨715, 578, 6, 8, 86⟩,
  ⟨715, 584, 6, 8, 86⟩,
  ⟨715, 586, 6, 8, 88⟩,
  ⟨715, 640, 6, 8, 70⟩,
  ⟨715, 641, 4, 8, 76⟩,
  ⟨715, 642, 6, 8, 84⟩,
  ⟨715, 648, 6, 8, 84⟩,
  ⟨715, 649, 4, 8, 78⟩,
  ⟨715, 650, 6, 8, 86⟩,
  ⟨715, 704, 6, 8, 82⟩,
  ⟨715, 706, 4, 8, 84⟩,
  ⟨715, 712, 6, 8, 84⟩,
  ⟨716, 4, 8, 8, 40⟩,
  ⟨716, 8, 8, 8, 40⟩,
  ⟨716, 64, 8, 6, 40⟩,
  ⟨716, 68, 8, 8, 64⟩,
  ⟨716, 72, 8, 8, 64⟩,
  ⟨716, 128, 8, 8, 40⟩,
  ⟨716, 132, 8, 8, 64⟩,
  ⟨716, 136, 8, 8, 64⟩,
  ⟨716, 192, 8, 8, 64⟩,
  ⟨716, 196, 6, 8, 72⟩,
  ⟨716, 200, 6, 8, 72⟩,
  ⟨716, 512, 8, 8, 40⟩,
  ⟨716, 516, 8, 8, 64⟩,
  ⟨716, 520, 8, 8, 64⟩,
  ⟨716, 576, 8, 8, 64⟩,
  ⟨716, 580, 6, 8, 72⟩,
  ⟨716, 584, 6, 8, 72⟩,
  ⟨716, 640, 6, 8, 62⟩,
  ⟨716, 644, 6, 8, 66⟩,
  ⟨716, 648, 6, 8, 66⟩,
  ⟨716, 704, 6, 8, 68⟩,
  ⟨716, 708, 6, 8, 60⟩,
  ⟨716, 712, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range715Keys : erdos1011PriceS10A4L7Range715Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range715Domain 715 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range715Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range715Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range715 {R J : Nat}
    (hR : 715 ≤ R ∧ R < 717) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range715Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range715Keys erdos1011PriceS10A4L7Range715Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range715
