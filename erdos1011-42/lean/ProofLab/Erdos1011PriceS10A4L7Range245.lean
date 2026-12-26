import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range245Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range245Table : List Erdos1011PriceWitness := [
  ⟨245, 1, 8, 6, 48⟩,
  ⟨245, 4, 8, 4, 46⟩,
  ⟨245, 5, 8, 6, 80⟩,
  ⟨245, 16, 8, 6, 48⟩,
  ⟨245, 17, 8, 8, 80⟩,
  ⟨245, 20, 8, 6, 80⟩,
  ⟨245, 21, 8, 8, 96⟩,
  ⟨245, 32, 8, 8, 48⟩,
  ⟨245, 33, 8, 8, 80⟩,
  ⟨245, 36, 8, 8, 80⟩,
  ⟨245, 37, 6, 8, 96⟩,
  ⟨245, 64, 8, 8, 48⟩,
  ⟨245, 68, 8, 8, 80⟩,
  ⟨245, 80, 8, 8, 80⟩,
  ⟨245, 84, 6, 8, 96⟩,
  ⟨245, 128, 8, 8, 48⟩,
  ⟨245, 129, 8, 8, 80⟩,
  ⟨245, 132, 8, 8, 80⟩,
  ⟨245, 133, 6, 8, 96⟩,
  ⟨245, 144, 8, 8, 80⟩,
  ⟨245, 145, 6, 8, 94⟩,
  ⟨245, 148, 6, 8, 96⟩,
  ⟨245, 149, 6, 8, 96⟩,
  ⟨245, 160, 6, 8, 76⟩,
  ⟨245, 161, 6, 8, 88⟩,
  ⟨245, 164, 6, 8, 90⟩,
  ⟨245, 165, 6, 8, 90⟩,
  ⟨245, 192, 6, 8, 76⟩,
  ⟨245, 196, 6, 8, 90⟩,
  ⟨245, 208, 6, 8, 88⟩,
  ⟨245, 212, 6, 8, 90⟩,
  ⟨246, 2, 8, 6, 48⟩,
  ⟨246, 4, 8, 6, 48⟩,
  ⟨246, 16, 8, 6, 48⟩,
  ⟨246, 18, 8, 8, 80⟩,
  ⟨246, 20, 8, 8, 80⟩,
  ⟨246, 32, 8, 8, 48⟩,
  ⟨246, 34, 6, 8, 78⟩,
  ⟨246, 36, 6, 8, 78⟩,
  ⟨246, 64, 8, 6, 48⟩,
  ⟨246, 66, 8, 8, 80⟩,
  ⟨246, 68, 8, 8, 80⟩,
  ⟨246, 80, 8, 8, 80⟩,
  ⟨246, 82, 6, 8, 96⟩,
  ⟨246, 84, 6, 8, 96⟩,
  ⟨246, 128, 8, 8, 48⟩,
  ⟨246, 130, 6, 8, 78⟩,
  ⟨246, 132, 6, 8, 78⟩,
  ⟨246, 144, 6, 8, 78⟩,
  ⟨246, 146, 6, 8, 90⟩,
  ⟨246, 148, 6, 8, 90⟩,
  ⟨246, 160, 6, 8, 72⟩,
  ⟨246, 162, 6, 8, 84⟩,
  ⟨246, 164, 6, 8, 84⟩,
  ⟨246, 192, 6, 8, 78⟩,
  ⟨246, 194, 6, 8, 90⟩,
  ⟨246, 196, 6, 8, 90⟩,
  ⟨246, 208, 6, 8, 90⟩,
  ⟨246, 210, 6, 8, 90⟩,
  ⟨246, 212, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L7Range245Keys : erdos1011PriceS10A4L7Range245Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range245Domain 245 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range245Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range245Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range245 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 247) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range245Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range245Keys erdos1011PriceS10A4L7Range245Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range245
