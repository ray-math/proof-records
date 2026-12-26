import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range245Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range245Table : List Erdos1011PriceWitness := [
  ⟨245, 1, 8, 6, 48⟩,
  ⟨245, 4, 8, 4, 46⟩,
  ⟨245, 5, 8, 6, 80⟩,
  ⟨245, 16, 8, 6, 48⟩,
  ⟨245, 20, 8, 6, 80⟩,
  ⟨245, 32, 8, 8, 48⟩,
  ⟨245, 33, 8, 8, 80⟩,
  ⟨245, 36, 8, 8, 80⟩,
  ⟨245, 37, 6, 8, 96⟩,
  ⟨245, 48, 8, 8, 80⟩,
  ⟨245, 52, 6, 8, 96⟩,
  ⟨245, 64, 8, 8, 48⟩,
  ⟨245, 65, 8, 8, 80⟩,
  ⟨245, 68, 8, 8, 80⟩,
  ⟨245, 69, 6, 8, 96⟩,
  ⟨245, 80, 8, 8, 80⟩,
  ⟨245, 84, 6, 8, 96⟩,
  ⟨245, 96, 6, 8, 76⟩,
  ⟨245, 97, 6, 8, 88⟩,
  ⟨245, 100, 6, 8, 90⟩,
  ⟨245, 101, 6, 8, 90⟩,
  ⟨245, 112, 6, 8, 88⟩,
  ⟨245, 116, 6, 8, 90⟩,
  ⟨245, 128, 8, 8, 48⟩,
  ⟨245, 129, 8, 8, 80⟩,
  ⟨245, 132, 8, 8, 80⟩,
  ⟨245, 133, 6, 8, 96⟩,
  ⟨245, 144, 8, 8, 80⟩,
  ⟨245, 148, 6, 8, 96⟩,
  ⟨245, 160, 6, 8, 76⟩,
  ⟨245, 161, 6, 8, 88⟩,
  ⟨245, 164, 6, 8, 90⟩,
  ⟨245, 165, 6, 8, 90⟩,
  ⟨245, 176, 6, 8, 88⟩,
  ⟨245, 180, 6, 8, 90⟩,
  ⟨245, 192, 6, 8, 76⟩,
  ⟨245, 193, 6, 8, 88⟩,
  ⟨245, 196, 6, 8, 90⟩,
  ⟨245, 197, 6, 8, 90⟩,
  ⟨245, 208, 6, 8, 88⟩,
  ⟨245, 212, 6, 8, 90⟩,
  ⟨245, 224, 4, 8, 82⟩,
  ⟨245, 225, 4, 8, 76⟩,
  ⟨245, 228, 4, 8, 84⟩,
  ⟨245, 240, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range245Keys : erdos1011PriceS10A4L5Range245Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range245Domain 245 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range245Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range245Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range245 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 246) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range245Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range245Keys erdos1011PriceS10A4L5Range245Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range245
