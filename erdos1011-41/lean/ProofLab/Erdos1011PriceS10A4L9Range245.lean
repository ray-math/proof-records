import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range245Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range245Table : List Erdos1011PriceWitness := [
  ⟨245, 1, 8, 4, 46⟩,
  ⟨245, 4, 8, 4, 46⟩,
  ⟨245, 5, 8, 6, 76⟩,
  ⟨245, 16, 8, 6, 48⟩,
  ⟨245, 17, 8, 6, 78⟩,
  ⟨245, 20, 8, 6, 80⟩,
  ⟨245, 21, 6, 6, 96⟩,
  ⟨245, 32, 8, 8, 48⟩,
  ⟨245, 33, 6, 8, 76⟩,
  ⟨245, 36, 6, 8, 76⟩,
  ⟨245, 37, 6, 8, 90⟩,
  ⟨245, 64, 8, 8, 48⟩,
  ⟨245, 65, 6, 8, 76⟩,
  ⟨245, 68, 6, 8, 76⟩,
  ⟨245, 69, 6, 8, 90⟩,
  ⟨245, 80, 6, 8, 74⟩,
  ⟨245, 81, 6, 8, 88⟩,
  ⟨245, 84, 6, 8, 88⟩,
  ⟨245, 85, 6, 8, 90⟩,
  ⟨245, 128, 8, 6, 48⟩,
  ⟨245, 129, 8, 6, 80⟩,
  ⟨245, 132, 8, 6, 78⟩,
  ⟨245, 133, 6, 6, 96⟩,
  ⟨245, 144, 6, 8, 80⟩,
  ⟨245, 145, 6, 8, 94⟩,
  ⟨245, 148, 6, 8, 94⟩,
  ⟨245, 149, 6, 8, 96⟩,
  ⟨245, 160, 6, 8, 74⟩,
  ⟨245, 161, 6, 8, 88⟩,
  ⟨245, 164, 6, 8, 88⟩,
  ⟨245, 165, 6, 8, 90⟩,
  ⟨246, 2, 6, 6, 48⟩,
  ⟨246, 4, 8, 6, 46⟩,
  ⟨246, 16, 8, 6, 46⟩,
  ⟨246, 18, 6, 6, 74⟩,
  ⟨246, 20, 6, 6, 76⟩,
  ⟨246, 32, 6, 8, 46⟩,
  ⟨246, 34, 6, 8, 70⟩,
  ⟨246, 36, 6, 8, 72⟩,
  ⟨246, 64, 6, 8, 46⟩,
  ⟨246, 66, 6, 8, 70⟩,
  ⟨246, 68, 6, 8, 72⟩,
  ⟨246, 80, 6, 8, 72⟩,
  ⟨246, 82, 6, 8, 84⟩,
  ⟨246, 84, 6, 8, 86⟩,
  ⟨246, 128, 6, 6, 48⟩,
  ⟨246, 130, 6, 8, 72⟩,
  ⟨246, 132, 6, 6, 74⟩,
  ⟨246, 144, 6, 6, 74⟩,
  ⟨246, 146, 6, 8, 86⟩,
  ⟨246, 148, 6, 8, 88⟩,
  ⟨246, 160, 6, 8, 70⟩,
  ⟨246, 162, 6, 8, 82⟩,
  ⟨246, 164, 6, 8, 84⟩]

theorem erdos1011PriceS10A4L9Range245Keys : erdos1011PriceS10A4L9Range245Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range245Domain 245 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range245Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range245Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range245 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 247) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range245Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range245Keys erdos1011PriceS10A4L9Range245Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range245
