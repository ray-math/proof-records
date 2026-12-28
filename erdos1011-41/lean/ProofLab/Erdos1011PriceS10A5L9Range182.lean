import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range182Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range182Table : List Erdos1011PriceWitness := [
  ⟨182, 2, 8, 8, 42⟩,
  ⟨182, 4, 8, 8, 42⟩,
  ⟨182, 16, 8, 8, 42⟩,
  ⟨182, 18, 6, 8, 66⟩,
  ⟨182, 20, 8, 8, 70⟩,
  ⟨182, 32, 8, 8, 42⟩,
  ⟨182, 34, 6, 8, 66⟩,
  ⟨182, 36, 8, 8, 66⟩,
  ⟨182, 128, 8, 6, 42⟩,
  ⟨182, 130, 6, 8, 66⟩,
  ⟨182, 132, 8, 8, 66⟩,
  ⟨182, 144, 8, 8, 66⟩,
  ⟨182, 146, 6, 8, 72⟩,
  ⟨182, 148, 8, 8, 80⟩,
  ⟨182, 160, 8, 8, 68⟩,
  ⟨182, 162, 6, 10, 74⟩,
  ⟨182, 164, 8, 8, 78⟩,
  ⟨183, 1, 8, 6, 50⟩,
  ⟨183, 2, 6, 8, 48⟩,
  ⟨183, 4, 8, 6, 50⟩,
  ⟨183, 5, 6, 8, 80⟩,
  ⟨183, 16, 8, 6, 50⟩,
  ⟨183, 17, 6, 8, 80⟩,
  ⟨183, 18, 6, 8, 74⟩,
  ⟨183, 20, 6, 8, 82⟩,
  ⟨183, 21, 6, 8, 96⟩,
  ⟨183, 32, 8, 6, 50⟩,
  ⟨183, 33, 6, 8, 80⟩,
  ⟨183, 34, 6, 8, 74⟩,
  ⟨183, 36, 6, 8, 80⟩,
  ⟨183, 37, 6, 8, 92⟩,
  ⟨183, 128, 8, 4, 48⟩,
  ⟨183, 129, 6, 6, 82⟩,
  ⟨183, 130, 6, 8, 74⟩,
  ⟨183, 132, 6, 6, 80⟩,
  ⟨183, 133, 6, 8, 94⟩,
  ⟨183, 144, 6, 6, 80⟩,
  ⟨183, 145, 6, 8, 94⟩,
  ⟨183, 146, 6, 8, 88⟩,
  ⟨183, 148, 6, 8, 96⟩,
  ⟨183, 149, 6, 8, 100⟩,
  ⟨183, 160, 6, 6, 82⟩,
  ⟨183, 161, 6, 8, 96⟩,
  ⟨183, 162, 6, 8, 90⟩,
  ⟨183, 164, 6, 8, 94⟩,
  ⟨183, 165, 6, 8, 98⟩,
  ⟨184, 8, 8, 8, 40⟩,
  ⟨184, 16, 8, 10, 36⟩,
  ⟨184, 32, 10, 8, 38⟩,
  ⟨184, 40, 8, 8, 58⟩,
  ⟨184, 128, 10, 6, 38⟩,
  ⟨184, 136, 8, 8, 56⟩,
  ⟨184, 144, 8, 10, 54⟩,
  ⟨184, 160, 8, 8, 58⟩,
  ⟨184, 168, 8, 10, 60⟩,
  ⟨185, 1, 8, 6, 46⟩,
  ⟨185, 8, 8, 8, 46⟩,
  ⟨185, 9, 8, 8, 70⟩,
  ⟨185, 16, 8, 10, 44⟩,
  ⟨185, 17, 8, 10, 70⟩,
  ⟨185, 32, 8, 8, 46⟩,
  ⟨185, 33, 8, 8, 70⟩,
  ⟨185, 40, 8, 8, 72⟩,
  ⟨185, 41, 8, 8, 80⟩,
  ⟨185, 128, 8, 6, 44⟩,
  ⟨185, 129, 8, 6, 70⟩,
  ⟨185, 136, 8, 8, 70⟩,
  ⟨185, 137, 8, 8, 78⟩,
  ⟨185, 144, 8, 8, 70⟩,
  ⟨185, 145, 8, 10, 80⟩,
  ⟨185, 160, 8, 8, 70⟩,
  ⟨185, 161, 8, 8, 80⟩,
  ⟨185, 168, 8, 8, 82⟩,
  ⟨185, 169, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L9Range182Keys : erdos1011PriceS10A5L9Range182Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range182Domain 182 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range182Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range182Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range182 {R J : Nat}
    (hR : 182 ≤ R ∧ R < 186) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range182Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range182Keys erdos1011PriceS10A5L9Range182Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range182
