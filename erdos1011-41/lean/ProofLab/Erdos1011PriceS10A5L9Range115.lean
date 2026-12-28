import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range115Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range115Table : List Erdos1011PriceWitness := [
  ⟨115, 1, 8, 8, 40⟩,
  ⟨115, 2, 8, 8, 40⟩,
  ⟨115, 16, 8, 8, 40⟩,
  ⟨115, 17, 8, 8, 66⟩,
  ⟨115, 18, 8, 8, 64⟩,
  ⟨115, 32, 8, 8, 40⟩,
  ⟨115, 33, 6, 8, 68⟩,
  ⟨115, 34, 6, 8, 68⟩,
  ⟨115, 64, 8, 8, 40⟩,
  ⟨115, 65, 8, 8, 64⟩,
  ⟨115, 66, 8, 8, 66⟩,
  ⟨115, 80, 8, 8, 66⟩,
  ⟨115, 81, 6, 8, 78⟩,
  ⟨115, 82, 6, 8, 78⟩,
  ⟨116, 4, 10, 6, 38⟩,
  ⟨116, 16, 10, 8, 38⟩,
  ⟨116, 20, 8, 8, 58⟩,
  ⟨116, 32, 8, 10, 36⟩,
  ⟨116, 36, 8, 10, 54⟩,
  ⟨116, 64, 8, 8, 40⟩,
  ⟨116, 68, 8, 8, 56⟩,
  ⟨116, 80, 8, 8, 58⟩,
  ⟨116, 84, 8, 10, 60⟩,
  ⟨117, 1, 8, 6, 46⟩,
  ⟨117, 4, 8, 6, 44⟩,
  ⟨117, 5, 8, 6, 70⟩,
  ⟨117, 16, 8, 8, 46⟩,
  ⟨117, 17, 8, 8, 70⟩,
  ⟨117, 20, 8, 8, 70⟩,
  ⟨117, 21, 8, 8, 80⟩,
  ⟨117, 32, 8, 10, 44⟩,
  ⟨117, 33, 8, 10, 70⟩,
  ⟨117, 36, 8, 8, 70⟩,
  ⟨117, 37, 8, 10, 80⟩,
  ⟨117, 64, 8, 8, 46⟩,
  ⟨117, 65, 8, 8, 70⟩,
  ⟨117, 68, 8, 8, 70⟩,
  ⟨117, 69, 8, 8, 78⟩,
  ⟨117, 80, 8, 8, 72⟩,
  ⟨117, 81, 8, 8, 80⟩,
  ⟨117, 84, 8, 8, 82⟩,
  ⟨117, 85, 8, 10, 76⟩,
  ⟨118, 2, 8, 8, 42⟩,
  ⟨118, 4, 8, 6, 42⟩,
  ⟨118, 16, 8, 6, 42⟩,
  ⟨118, 18, 8, 8, 66⟩,
  ⟨118, 20, 8, 8, 68⟩,
  ⟨118, 32, 8, 8, 42⟩,
  ⟨118, 34, 6, 10, 64⟩,
  ⟨118, 36, 6, 8, 66⟩,
  ⟨118, 64, 8, 8, 42⟩,
  ⟨118, 66, 8, 8, 68⟩,
  ⟨118, 68, 8, 8, 66⟩,
  ⟨118, 80, 8, 8, 66⟩,
  ⟨118, 82, 8, 8, 78⟩,
  ⟨118, 84, 8, 8, 80⟩,
  ⟨119, 1, 6, 6, 48⟩,
  ⟨119, 2, 6, 8, 46⟩,
  ⟨119, 4, 8, 6, 46⟩,
  ⟨119, 5, 6, 6, 74⟩,
  ⟨119, 16, 8, 6, 46⟩,
  ⟨119, 17, 6, 6, 74⟩,
  ⟨119, 18, 6, 8, 72⟩,
  ⟨119, 20, 6, 6, 76⟩,
  ⟨119, 21, 6, 8, 90⟩,
  ⟨119, 32, 6, 8, 46⟩,
  ⟨119, 33, 6, 8, 72⟩,
  ⟨119, 34, 6, 8, 72⟩,
  ⟨119, 36, 6, 8, 72⟩,
  ⟨119, 37, 6, 8, 88⟩,
  ⟨119, 64, 6, 6, 48⟩,
  ⟨119, 65, 6, 8, 72⟩,
  ⟨119, 66, 6, 8, 72⟩,
  ⟨119, 68, 6, 6, 74⟩,
  ⟨119, 69, 6, 8, 86⟩,
  ⟨119, 80, 6, 6, 74⟩,
  ⟨119, 81, 6, 8, 86⟩,
  ⟨119, 82, 6, 8, 88⟩,
  ⟨119, 84, 6, 8, 90⟩,
  ⟨119, 85, 6, 8, 94⟩]

theorem erdos1011PriceS10A5L9Range115Keys : erdos1011PriceS10A5L9Range115Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range115Domain 115 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range115Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range115Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range115 {R J : Nat}
    (hR : 115 ≤ R ∧ R < 120) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range115Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range115Keys erdos1011PriceS10A5L9Range115Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range115
