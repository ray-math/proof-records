import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range231Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range231Table : List Erdos1011PriceWitness := [
  ⟨231, 1, 8, 6, 46⟩,
  ⟨231, 2, 6, 8, 46⟩,
  ⟨231, 4, 6, 6, 48⟩,
  ⟨231, 5, 6, 6, 74⟩,
  ⟨231, 32, 6, 6, 48⟩,
  ⟨231, 33, 6, 6, 74⟩,
  ⟨231, 34, 6, 8, 72⟩,
  ⟨231, 36, 6, 8, 72⟩,
  ⟨231, 37, 6, 8, 86⟩,
  ⟨231, 64, 6, 8, 46⟩,
  ⟨231, 65, 6, 8, 72⟩,
  ⟨231, 66, 6, 8, 72⟩,
  ⟨231, 68, 6, 8, 72⟩,
  ⟨231, 69, 6, 8, 88⟩,
  ⟨231, 128, 8, 6, 46⟩,
  ⟨231, 129, 6, 6, 76⟩,
  ⟨231, 130, 6, 8, 72⟩,
  ⟨231, 132, 6, 6, 74⟩,
  ⟨231, 133, 6, 8, 90⟩,
  ⟨231, 160, 6, 6, 74⟩,
  ⟨231, 161, 6, 8, 90⟩,
  ⟨231, 162, 6, 8, 88⟩,
  ⟨231, 164, 6, 8, 86⟩,
  ⟨231, 165, 6, 8, 94⟩,
  ⟨232, 8, 10, 6, 38⟩,
  ⟨232, 32, 10, 8, 38⟩,
  ⟨232, 40, 8, 8, 58⟩,
  ⟨232, 64, 8, 10, 36⟩,
  ⟨232, 72, 8, 10, 54⟩,
  ⟨232, 128, 8, 8, 40⟩,
  ⟨232, 136, 8, 8, 56⟩,
  ⟨232, 160, 8, 8, 58⟩,
  ⟨232, 168, 8, 10, 60⟩,
  ⟨233, 1, 8, 6, 44⟩,
  ⟨233, 8, 8, 6, 44⟩,
  ⟨233, 9, 8, 6, 68⟩,
  ⟨233, 32, 8, 8, 44⟩,
  ⟨233, 33, 8, 8, 68⟩,
  ⟨233, 40, 8, 8, 70⟩,
  ⟨233, 41, 8, 8, 78⟩,
  ⟨233, 64, 8, 10, 42⟩,
  ⟨233, 65, 6, 10, 66⟩,
  ⟨233, 72, 6, 10, 66⟩,
  ⟨233, 73, 6, 10, 74⟩,
  ⟨233, 128, 8, 8, 44⟩,
  ⟨233, 129, 8, 8, 70⟩,
  ⟨233, 136, 8, 8, 68⟩,
  ⟨233, 137, 8, 8, 78⟩,
  ⟨233, 160, 8, 8, 68⟩,
  ⟨233, 161, 8, 8, 80⟩,
  ⟨233, 168, 8, 8, 80⟩,
  ⟨233, 169, 8, 10, 76⟩,
  ⟨234, 2, 8, 6, 46⟩,
  ⟨234, 8, 8, 6, 44⟩,
  ⟨234, 10, 8, 6, 70⟩,
  ⟨234, 32, 8, 8, 46⟩,
  ⟨234, 34, 8, 8, 70⟩,
  ⟨234, 40, 8, 8, 70⟩,
  ⟨234, 42, 8, 8, 80⟩,
  ⟨234, 64, 8, 10, 44⟩,
  ⟨234, 66, 8, 10, 70⟩,
  ⟨234, 72, 8, 8, 70⟩,
  ⟨234, 74, 8, 10, 80⟩,
  ⟨234, 128, 8, 8, 46⟩,
  ⟨234, 130, 8, 8, 70⟩,
  ⟨234, 136, 8, 8, 70⟩,
  ⟨234, 138, 8, 8, 78⟩,
  ⟨234, 160, 8, 8, 72⟩,
  ⟨234, 162, 8, 8, 80⟩,
  ⟨234, 168, 8, 8, 82⟩,
  ⟨234, 170, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L9Range231Keys : erdos1011PriceS10A5L9Range231Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range231Domain 231 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range231Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range231Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range231 {R J : Nat}
    (hR : 231 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range231Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range231Keys erdos1011PriceS10A5L9Range231Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range231
