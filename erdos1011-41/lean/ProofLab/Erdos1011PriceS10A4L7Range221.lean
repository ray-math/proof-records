import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range221Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range221Table : List Erdos1011PriceWitness := [
  ⟨221, 1, 8, 6, 48⟩,
  ⟨221, 4, 8, 6, 48⟩,
  ⟨221, 5, 8, 8, 80⟩,
  ⟨221, 8, 8, 8, 48⟩,
  ⟨221, 9, 6, 8, 78⟩,
  ⟨221, 16, 8, 6, 48⟩,
  ⟨221, 17, 8, 8, 80⟩,
  ⟨221, 20, 8, 8, 80⟩,
  ⟨221, 21, 6, 8, 96⟩,
  ⟨221, 64, 8, 6, 48⟩,
  ⟨221, 68, 8, 8, 80⟩,
  ⟨221, 72, 6, 8, 78⟩,
  ⟨221, 80, 8, 8, 80⟩,
  ⟨221, 84, 6, 8, 96⟩,
  ⟨221, 128, 8, 8, 48⟩,
  ⟨221, 129, 6, 8, 78⟩,
  ⟨221, 132, 6, 8, 78⟩,
  ⟨221, 133, 6, 8, 90⟩,
  ⟨221, 136, 6, 8, 72⟩,
  ⟨221, 137, 6, 8, 84⟩,
  ⟨221, 144, 6, 8, 78⟩,
  ⟨221, 145, 6, 8, 90⟩,
  ⟨221, 148, 6, 8, 90⟩,
  ⟨221, 149, 6, 8, 90⟩,
  ⟨221, 192, 6, 8, 78⟩,
  ⟨221, 196, 6, 8, 90⟩,
  ⟨221, 200, 6, 8, 84⟩,
  ⟨221, 208, 6, 8, 90⟩,
  ⟨221, 212, 6, 8, 90⟩,
  ⟨222, 2, 8, 6, 48⟩,
  ⟨222, 4, 8, 8, 48⟩,
  ⟨222, 8, 8, 8, 48⟩,
  ⟨222, 10, 8, 8, 80⟩,
  ⟨222, 16, 8, 6, 48⟩,
  ⟨222, 18, 8, 8, 80⟩,
  ⟨222, 20, 8, 8, 80⟩,
  ⟨222, 64, 8, 4, 46⟩,
  ⟨222, 66, 8, 6, 80⟩,
  ⟨222, 68, 8, 8, 80⟩,
  ⟨222, 72, 8, 8, 80⟩,
  ⟨222, 74, 6, 8, 96⟩,
  ⟨222, 80, 8, 6, 80⟩,
  ⟨222, 82, 8, 8, 96⟩,
  ⟨222, 84, 6, 8, 96⟩,
  ⟨222, 128, 8, 8, 48⟩,
  ⟨222, 130, 8, 8, 80⟩,
  ⟨222, 132, 6, 8, 76⟩,
  ⟨222, 136, 6, 8, 76⟩,
  ⟨222, 138, 6, 8, 88⟩,
  ⟨222, 144, 8, 8, 80⟩,
  ⟨222, 146, 6, 8, 94⟩,
  ⟨222, 148, 6, 8, 88⟩,
  ⟨222, 192, 8, 8, 80⟩,
  ⟨222, 194, 6, 8, 96⟩,
  ⟨222, 196, 6, 8, 90⟩,
  ⟨222, 200, 6, 8, 90⟩,
  ⟨222, 202, 6, 8, 90⟩,
  ⟨222, 208, 6, 8, 96⟩,
  ⟨222, 210, 6, 8, 96⟩,
  ⟨222, 212, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L7Range221Keys : erdos1011PriceS10A4L7Range221Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range221Domain 221 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range221Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range221Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range221 {R J : Nat}
    (hR : 221 ≤ R ∧ R < 223) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range221Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range221Keys erdos1011PriceS10A4L7Range221Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range221
