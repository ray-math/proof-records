import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range715Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range715Table : List Erdos1011PriceWitness := [
  ⟨715, 1, 8, 6, 48⟩,
  ⟨715, 2, 8, 6, 48⟩,
  ⟨715, 8, 8, 4, 46⟩,
  ⟨715, 9, 8, 6, 80⟩,
  ⟨715, 10, 8, 6, 80⟩,
  ⟨715, 64, 8, 8, 48⟩,
  ⟨715, 65, 8, 8, 80⟩,
  ⟨715, 66, 8, 8, 80⟩,
  ⟨715, 72, 8, 8, 80⟩,
  ⟨715, 73, 6, 8, 96⟩,
  ⟨715, 74, 6, 8, 96⟩,
  ⟨715, 128, 8, 8, 48⟩,
  ⟨715, 129, 8, 8, 80⟩,
  ⟨715, 130, 8, 8, 80⟩,
  ⟨715, 136, 8, 8, 80⟩,
  ⟨715, 137, 6, 8, 96⟩,
  ⟨715, 138, 6, 8, 96⟩,
  ⟨715, 192, 6, 8, 76⟩,
  ⟨715, 193, 6, 8, 88⟩,
  ⟨715, 194, 6, 8, 88⟩,
  ⟨715, 200, 6, 8, 90⟩,
  ⟨715, 201, 6, 8, 90⟩,
  ⟨715, 202, 6, 8, 90⟩,
  ⟨715, 512, 8, 8, 48⟩,
  ⟨715, 513, 8, 8, 80⟩,
  ⟨715, 514, 8, 8, 80⟩,
  ⟨715, 520, 8, 8, 80⟩,
  ⟨715, 521, 6, 8, 96⟩,
  ⟨715, 522, 6, 8, 96⟩,
  ⟨715, 576, 6, 8, 76⟩,
  ⟨715, 577, 6, 8, 88⟩,
  ⟨715, 578, 6, 8, 88⟩,
  ⟨715, 584, 6, 8, 90⟩,
  ⟨715, 585, 6, 8, 90⟩,
  ⟨715, 586, 6, 8, 90⟩,
  ⟨715, 640, 6, 8, 76⟩,
  ⟨715, 641, 6, 8, 88⟩,
  ⟨715, 642, 6, 8, 88⟩,
  ⟨715, 648, 6, 8, 90⟩,
  ⟨715, 649, 6, 8, 90⟩,
  ⟨715, 650, 6, 8, 90⟩,
  ⟨715, 704, 4, 8, 82⟩,
  ⟨715, 705, 4, 8, 76⟩,
  ⟨715, 706, 4, 8, 76⟩,
  ⟨715, 712, 4, 8, 84⟩,
  ⟨716, 4, 8, 8, 40⟩,
  ⟨716, 8, 8, 8, 40⟩,
  ⟨716, 64, 8, 8, 40⟩,
  ⟨716, 68, 8, 8, 64⟩,
  ⟨716, 72, 8, 8, 64⟩,
  ⟨716, 128, 8, 8, 40⟩,
  ⟨716, 132, 8, 8, 64⟩,
  ⟨716, 136, 8, 8, 64⟩,
  ⟨716, 192, 8, 8, 64⟩,
  ⟨716, 196, 8, 8, 72⟩,
  ⟨716, 200, 8, 8, 72⟩,
  ⟨716, 512, 8, 8, 40⟩,
  ⟨716, 516, 8, 8, 64⟩,
  ⟨716, 520, 8, 8, 64⟩,
  ⟨716, 576, 8, 8, 64⟩,
  ⟨716, 580, 8, 8, 72⟩,
  ⟨716, 584, 8, 8, 72⟩,
  ⟨716, 640, 8, 8, 64⟩,
  ⟨716, 644, 8, 8, 72⟩,
  ⟨716, 648, 8, 8, 72⟩,
  ⟨716, 704, 6, 8, 68⟩,
  ⟨716, 708, 6, 8, 60⟩,
  ⟨716, 712, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range715Keys : erdos1011PriceS10A4L5Range715Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range715Domain 715 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range715Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range715Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range715 {R J : Nat}
    (hR : 715 ≤ R ∧ R < 717) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range715Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range715Keys erdos1011PriceS10A4L5Range715Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range715
