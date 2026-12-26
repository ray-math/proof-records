import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range115Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range115Table : List Erdos1011PriceWitness := [
  ⟨115, 1, 8, 8, 40⟩,
  ⟨115, 2, 8, 8, 40⟩,
  ⟨115, 16, 8, 8, 40⟩,
  ⟨115, 17, 8, 8, 64⟩,
  ⟨115, 18, 8, 8, 64⟩,
  ⟨115, 32, 8, 8, 40⟩,
  ⟨115, 33, 8, 8, 64⟩,
  ⟨115, 34, 8, 8, 64⟩,
  ⟨115, 64, 8, 8, 40⟩,
  ⟨115, 66, 8, 8, 64⟩,
  ⟨115, 80, 8, 8, 64⟩,
  ⟨115, 82, 8, 8, 72⟩,
  ⟨116, 4, 8, 8, 32⟩,
  ⟨116, 16, 8, 8, 32⟩,
  ⟨116, 20, 8, 8, 48⟩,
  ⟨116, 32, 8, 8, 32⟩,
  ⟨116, 36, 8, 8, 48⟩,
  ⟨116, 64, 8, 8, 32⟩,
  ⟨116, 68, 8, 8, 48⟩,
  ⟨116, 80, 8, 8, 48⟩,
  ⟨116, 84, 8, 8, 48⟩,
  ⟨117, 1, 8, 8, 40⟩,
  ⟨117, 4, 8, 6, 40⟩,
  ⟨117, 5, 8, 8, 64⟩,
  ⟨117, 16, 8, 8, 40⟩,
  ⟨117, 17, 8, 8, 64⟩,
  ⟨117, 20, 8, 8, 64⟩,
  ⟨117, 21, 8, 8, 72⟩,
  ⟨117, 32, 8, 8, 40⟩,
  ⟨117, 33, 8, 8, 64⟩,
  ⟨117, 36, 8, 8, 64⟩,
  ⟨117, 37, 8, 8, 72⟩,
  ⟨117, 64, 8, 8, 40⟩,
  ⟨117, 68, 8, 8, 64⟩,
  ⟨117, 80, 8, 8, 64⟩,
  ⟨117, 84, 8, 8, 72⟩,
  ⟨118, 2, 8, 8, 40⟩,
  ⟨118, 4, 8, 8, 40⟩,
  ⟨118, 16, 8, 8, 40⟩,
  ⟨118, 18, 8, 8, 64⟩,
  ⟨118, 20, 8, 8, 64⟩,
  ⟨118, 32, 8, 8, 40⟩,
  ⟨118, 34, 8, 8, 64⟩,
  ⟨118, 36, 8, 8, 64⟩,
  ⟨118, 64, 8, 8, 40⟩,
  ⟨118, 66, 8, 8, 64⟩,
  ⟨118, 68, 8, 8, 64⟩,
  ⟨118, 80, 8, 8, 64⟩,
  ⟨118, 82, 8, 8, 72⟩,
  ⟨118, 84, 8, 8, 72⟩,
  ⟨119, 1, 8, 8, 48⟩,
  ⟨119, 2, 8, 8, 48⟩,
  ⟨119, 4, 8, 6, 48⟩,
  ⟨119, 5, 8, 8, 80⟩,
  ⟨119, 16, 8, 6, 48⟩,
  ⟨119, 17, 8, 8, 80⟩,
  ⟨119, 18, 8, 8, 80⟩,
  ⟨119, 20, 8, 8, 80⟩,
  ⟨119, 21, 8, 8, 96⟩,
  ⟨119, 32, 8, 8, 48⟩,
  ⟨119, 33, 8, 8, 80⟩,
  ⟨119, 34, 8, 8, 80⟩,
  ⟨119, 36, 8, 8, 80⟩,
  ⟨119, 37, 6, 8, 96⟩,
  ⟨119, 64, 8, 8, 48⟩,
  ⟨119, 66, 8, 8, 80⟩,
  ⟨119, 68, 8, 8, 80⟩,
  ⟨119, 80, 8, 8, 80⟩,
  ⟨119, 82, 6, 8, 96⟩,
  ⟨119, 84, 8, 8, 96⟩,
  ⟨120, 8, 8, 8, 32⟩,
  ⟨120, 16, 8, 8, 32⟩,
  ⟨120, 32, 8, 8, 32⟩,
  ⟨120, 40, 8, 8, 48⟩,
  ⟨120, 64, 8, 8, 32⟩,
  ⟨120, 72, 8, 8, 48⟩,
  ⟨120, 80, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range115Keys : erdos1011PriceS10A4L7Range115Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range115Domain 115 6 := by decide +kernel

theorem erdos1011PriceS10A4L7Range115Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range115Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range115 {R J : Nat}
    (hR : 115 ≤ R ∧ R < 121) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range115Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range115Keys erdos1011PriceS10A4L7Range115Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range115
