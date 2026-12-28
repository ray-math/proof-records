import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range317Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range317Table : List Erdos1011PriceWitness := [
  ⟨317, 1, 8, 4, 46⟩,
  ⟨317, 4, 8, 6, 48⟩,
  ⟨317, 5, 8, 6, 80⟩,
  ⟨317, 8, 8, 8, 48⟩,
  ⟨317, 9, 8, 8, 80⟩,
  ⟨317, 16, 8, 8, 48⟩,
  ⟨317, 17, 8, 8, 80⟩,
  ⟨317, 20, 8, 8, 80⟩,
  ⟨317, 21, 6, 8, 96⟩,
  ⟨317, 32, 8, 6, 48⟩,
  ⟨317, 33, 8, 6, 80⟩,
  ⟨317, 36, 8, 8, 80⟩,
  ⟨317, 37, 8, 8, 96⟩,
  ⟨317, 40, 8, 8, 80⟩,
  ⟨317, 41, 6, 8, 96⟩,
  ⟨317, 256, 8, 8, 48⟩,
  ⟨317, 257, 8, 8, 80⟩,
  ⟨317, 260, 8, 8, 80⟩,
  ⟨317, 261, 6, 8, 96⟩,
  ⟨317, 264, 6, 8, 76⟩,
  ⟨317, 265, 6, 8, 90⟩,
  ⟨317, 272, 6, 8, 76⟩,
  ⟨317, 273, 6, 8, 90⟩,
  ⟨317, 276, 6, 8, 88⟩,
  ⟨317, 277, 6, 8, 90⟩,
  ⟨317, 288, 8, 8, 80⟩,
  ⟨317, 289, 6, 8, 96⟩,
  ⟨317, 292, 6, 8, 94⟩,
  ⟨317, 293, 6, 8, 96⟩,
  ⟨317, 296, 6, 8, 88⟩,
  ⟨317, 297, 6, 8, 90⟩,
  ⟨318, 2, 8, 6, 48⟩,
  ⟨318, 4, 8, 8, 48⟩,
  ⟨318, 8, 8, 8, 48⟩,
  ⟨318, 10, 6, 8, 78⟩,
  ⟨318, 16, 8, 8, 48⟩,
  ⟨318, 18, 6, 8, 78⟩,
  ⟨318, 20, 6, 8, 76⟩,
  ⟨318, 32, 8, 6, 48⟩,
  ⟨318, 34, 6, 8, 80⟩,
  ⟨318, 36, 6, 8, 78⟩,
  ⟨318, 40, 6, 8, 78⟩,
  ⟨318, 42, 6, 8, 90⟩,
  ⟨318, 256, 8, 8, 48⟩,
  ⟨318, 258, 6, 8, 78⟩,
  ⟨318, 260, 6, 8, 76⟩,
  ⟨318, 264, 6, 8, 76⟩,
  ⟨318, 266, 6, 8, 88⟩,
  ⟨318, 272, 6, 8, 76⟩,
  ⟨318, 274, 6, 8, 88⟩,
  ⟨318, 276, 6, 8, 86⟩,
  ⟨318, 288, 6, 8, 78⟩,
  ⟨318, 290, 6, 8, 90⟩,
  ⟨318, 292, 6, 8, 88⟩,
  ⟨318, 296, 6, 8, 88⟩,
  ⟨318, 298, 6, 8, 88⟩]

theorem erdos1011PriceS10A4L7Range317Keys : erdos1011PriceS10A4L7Range317Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range317Domain 317 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range317Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range317Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range317 {R J : Nat}
    (hR : 317 ≤ R ∧ R < 319) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range317Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range317Keys erdos1011PriceS10A4L7Range317Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range317
