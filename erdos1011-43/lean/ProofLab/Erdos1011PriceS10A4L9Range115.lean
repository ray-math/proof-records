import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range115Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range115Table : List Erdos1011PriceWitness := [
  ⟨115, 1, 8, 8, 40⟩,
  ⟨115, 2, 8, 8, 40⟩,
  ⟨115, 16, 8, 8, 40⟩,
  ⟨115, 17, 8, 8, 64⟩,
  ⟨115, 18, 8, 8, 64⟩,
  ⟨115, 32, 8, 8, 40⟩,
  ⟨115, 33, 6, 8, 64⟩,
  ⟨115, 34, 6, 8, 64⟩,
  ⟨115, 64, 8, 8, 40⟩,
  ⟨115, 65, 8, 8, 64⟩,
  ⟨115, 66, 8, 8, 64⟩,
  ⟨115, 80, 8, 8, 64⟩,
  ⟨115, 81, 6, 8, 72⟩,
  ⟨115, 82, 6, 8, 72⟩,
  ⟨116, 4, 8, 6, 32⟩,
  ⟨116, 16, 8, 8, 32⟩,
  ⟨116, 20, 8, 8, 48⟩,
  ⟨116, 32, 8, 8, 32⟩,
  ⟨116, 36, 8, 8, 48⟩,
  ⟨116, 64, 8, 8, 32⟩,
  ⟨116, 68, 8, 8, 48⟩,
  ⟨116, 80, 8, 8, 48⟩,
  ⟨116, 84, 8, 8, 48⟩,
  ⟨117, 1, 8, 6, 40⟩,
  ⟨117, 4, 8, 6, 38⟩,
  ⟨117, 5, 8, 6, 64⟩,
  ⟨117, 16, 8, 8, 40⟩,
  ⟨117, 17, 8, 8, 64⟩,
  ⟨117, 20, 8, 8, 64⟩,
  ⟨117, 21, 8, 8, 72⟩,
  ⟨117, 32, 8, 8, 40⟩,
  ⟨117, 33, 6, 8, 64⟩,
  ⟨117, 36, 8, 8, 64⟩,
  ⟨117, 37, 6, 8, 72⟩,
  ⟨117, 64, 8, 8, 40⟩,
  ⟨117, 65, 8, 8, 64⟩,
  ⟨117, 68, 8, 8, 64⟩,
  ⟨117, 69, 8, 8, 72⟩,
  ⟨117, 80, 8, 8, 64⟩,
  ⟨117, 81, 8, 8, 72⟩,
  ⟨117, 84, 8, 8, 72⟩,
  ⟨117, 85, 8, 8, 64⟩,
  ⟨118, 2, 8, 8, 40⟩,
  ⟨118, 4, 8, 6, 40⟩,
  ⟨118, 16, 8, 6, 40⟩,
  ⟨118, 18, 8, 8, 64⟩,
  ⟨118, 20, 8, 8, 64⟩,
  ⟨118, 32, 8, 8, 40⟩,
  ⟨118, 34, 6, 8, 60⟩,
  ⟨118, 36, 6, 8, 62⟩,
  ⟨118, 64, 8, 8, 40⟩,
  ⟨118, 66, 8, 8, 64⟩,
  ⟨118, 68, 8, 8, 64⟩,
  ⟨118, 80, 8, 8, 64⟩,
  ⟨118, 82, 6, 8, 72⟩,
  ⟨118, 84, 8, 8, 72⟩,
  ⟨119, 1, 6, 6, 48⟩,
  ⟨119, 2, 6, 8, 46⟩,
  ⟨119, 4, 8, 6, 46⟩,
  ⟨119, 5, 6, 6, 74⟩,
  ⟨119, 16, 8, 6, 46⟩,
  ⟨119, 17, 6, 6, 74⟩,
  ⟨119, 18, 6, 8, 72⟩,
  ⟨119, 20, 6, 6, 76⟩,
  ⟨119, 21, 6, 8, 88⟩,
  ⟨119, 32, 6, 8, 46⟩,
  ⟨119, 33, 6, 8, 70⟩,
  ⟨119, 34, 6, 8, 68⟩,
  ⟨119, 36, 6, 8, 72⟩,
  ⟨119, 37, 6, 8, 84⟩,
  ⟨119, 64, 6, 6, 48⟩,
  ⟨119, 65, 6, 8, 72⟩,
  ⟨119, 66, 6, 8, 70⟩,
  ⟨119, 68, 6, 6, 74⟩,
  ⟨119, 69, 6, 8, 86⟩,
  ⟨119, 80, 6, 6, 74⟩,
  ⟨119, 81, 6, 8, 86⟩,
  ⟨119, 82, 6, 8, 84⟩,
  ⟨119, 84, 6, 8, 88⟩,
  ⟨119, 85, 6, 8, 88⟩]

theorem erdos1011PriceS10A4L9Range115Keys : erdos1011PriceS10A4L9Range115Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range115Domain 115 5 := by decide +kernel

theorem erdos1011PriceS10A4L9Range115Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range115Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range115 {R J : Nat}
    (hR : 115 ≤ R ∧ R < 120) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range115Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range115Keys erdos1011PriceS10A4L9Range115Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range115
