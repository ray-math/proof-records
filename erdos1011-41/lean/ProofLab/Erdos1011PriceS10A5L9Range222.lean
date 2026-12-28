import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range222Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range222Table : List Erdos1011PriceWitness := [
  ⟨222, 2, 6, 6, 48⟩,
  ⟨222, 4, 6, 8, 46⟩,
  ⟨222, 8, 6, 8, 46⟩,
  ⟨222, 10, 6, 8, 72⟩,
  ⟨222, 16, 8, 6, 46⟩,
  ⟨222, 18, 6, 6, 74⟩,
  ⟨222, 20, 6, 8, 72⟩,
  ⟨222, 64, 8, 6, 46⟩,
  ⟨222, 66, 6, 6, 74⟩,
  ⟨222, 68, 6, 8, 72⟩,
  ⟨222, 72, 6, 8, 72⟩,
  ⟨222, 74, 6, 8, 88⟩,
  ⟨222, 80, 6, 6, 76⟩,
  ⟨222, 82, 6, 8, 90⟩,
  ⟨222, 84, 6, 8, 90⟩,
  ⟨222, 128, 6, 6, 48⟩,
  ⟨222, 130, 6, 8, 72⟩,
  ⟨222, 132, 6, 8, 72⟩,
  ⟨222, 136, 6, 8, 72⟩,
  ⟨222, 138, 6, 8, 88⟩,
  ⟨222, 144, 6, 6, 74⟩,
  ⟨222, 146, 6, 8, 86⟩,
  ⟨222, 148, 6, 8, 88⟩,
  ⟨223, 1, 6, 4, 48⟩,
  ⟨223, 2, 6, 6, 48⟩,
  ⟨223, 4, 6, 6, 48⟩,
  ⟨223, 5, 6, 6, 80⟩,
  ⟨223, 8, 6, 6, 48⟩,
  ⟨223, 9, 6, 6, 80⟩,
  ⟨223, 10, 4, 8, 76⟩,
  ⟨223, 16, 6, 4, 48⟩,
  ⟨223, 17, 6, 6, 78⟩,
  ⟨223, 18, 6, 6, 80⟩,
  ⟨223, 20, 6, 6, 80⟩,
  ⟨223, 21, 4, 8, 98⟩,
  ⟨223, 64, 6, 4, 48⟩,
  ⟨223, 65, 6, 6, 78⟩,
  ⟨223, 66, 6, 6, 80⟩,
  ⟨223, 68, 6, 6, 80⟩,
  ⟨223, 69, 4, 8, 98⟩,
  ⟨223, 72, 6, 6, 80⟩,
  ⟨223, 73, 4, 8, 96⟩,
  ⟨223, 74, 4, 8, 92⟩,
  ⟨223, 80, 6, 6, 80⟩,
  ⟨223, 81, 6, 6, 100⟩,
  ⟨223, 82, 4, 8, 98⟩,
  ⟨223, 84, 4, 8, 100⟩,
  ⟨223, 85, 4, 8, 108⟩,
  ⟨223, 128, 6, 4, 48⟩,
  ⟨223, 129, 6, 6, 80⟩,
  ⟨223, 130, 6, 6, 80⟩,
  ⟨223, 132, 6, 6, 80⟩,
  ⟨223, 133, 4, 8, 100⟩,
  ⟨223, 136, 6, 6, 80⟩,
  ⟨223, 137, 4, 8, 98⟩,
  ⟨223, 138, 4, 8, 92⟩,
  ⟨223, 144, 6, 6, 78⟩,
  ⟨223, 145, 6, 6, 100⟩,
  ⟨223, 146, 4, 8, 96⟩,
  ⟨223, 148, 4, 8, 98⟩,
  ⟨223, 149, 4, 8, 108⟩,
  ⟨224, 32, 10, 8, 30⟩,
  ⟨224, 64, 8, 10, 30⟩,
  ⟨224, 128, 10, 8, 30⟩,
  ⟨224, 160, 10, 10, 40⟩,
  ⟨225, 1, 10, 6, 38⟩,
  ⟨225, 32, 8, 8, 40⟩,
  ⟨225, 33, 8, 8, 56⟩,
  ⟨225, 64, 8, 10, 36⟩,
  ⟨225, 65, 8, 10, 54⟩,
  ⟨225, 128, 10, 8, 38⟩,
  ⟨225, 129, 8, 8, 58⟩,
  ⟨225, 160, 8, 8, 58⟩,
  ⟨225, 161, 8, 10, 60⟩]

theorem erdos1011PriceS10A5L9Range222Keys : erdos1011PriceS10A5L9Range222Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range222Domain 222 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range222Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range222Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range222 {R J : Nat}
    (hR : 222 ≤ R ∧ R < 226) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range222Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range222Keys erdos1011PriceS10A5L9Range222Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range222
