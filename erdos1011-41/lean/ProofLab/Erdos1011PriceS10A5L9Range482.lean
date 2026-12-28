import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range482Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range482Table : List Erdos1011PriceWitness := [
  ⟨482, 2, 8, 6, 42⟩,
  ⟨482, 32, 8, 8, 44⟩,
  ⟨482, 34, 8, 8, 68⟩,
  ⟨482, 64, 8, 8, 44⟩,
  ⟨482, 66, 8, 8, 68⟩,
  ⟨482, 128, 8, 8, 44⟩,
  ⟨482, 130, 8, 8, 68⟩,
  ⟨482, 160, 8, 10, 70⟩,
  ⟨482, 162, 8, 10, 80⟩,
  ⟨482, 256, 8, 6, 44⟩,
  ⟨482, 258, 8, 8, 68⟩,
  ⟨482, 288, 8, 8, 68⟩,
  ⟨482, 290, 8, 8, 78⟩,
  ⟨482, 320, 8, 8, 70⟩,
  ⟨482, 322, 8, 10, 80⟩,
  ⟨483, 1, 6, 6, 44⟩,
  ⟨483, 2, 6, 6, 44⟩,
  ⟨483, 32, 6, 6, 44⟩,
  ⟨483, 33, 6, 8, 70⟩,
  ⟨483, 34, 6, 6, 70⟩,
  ⟨483, 64, 6, 6, 44⟩,
  ⟨483, 65, 6, 8, 70⟩,
  ⟨483, 66, 6, 8, 70⟩,
  ⟨483, 128, 6, 6, 44⟩,
  ⟨483, 129, 6, 8, 70⟩,
  ⟨483, 130, 6, 8, 70⟩,
  ⟨483, 160, 6, 8, 70⟩,
  ⟨483, 161, 6, 8, 88⟩,
  ⟨483, 162, 6, 8, 86⟩,
  ⟨483, 256, 6, 6, 44⟩,
  ⟨483, 258, 6, 8, 70⟩,
  ⟨483, 288, 6, 8, 70⟩,
  ⟨483, 290, 6, 8, 86⟩,
  ⟨483, 320, 6, 8, 70⟩,
  ⟨483, 322, 6, 8, 88⟩,
  ⟨484, 4, 8, 6, 40⟩,
  ⟨484, 32, 8, 8, 40⟩,
  ⟨484, 36, 8, 8, 64⟩,
  ⟨484, 64, 8, 8, 40⟩,
  ⟨484, 68, 8, 8, 66⟩,
  ⟨484, 128, 8, 8, 40⟩,
  ⟨484, 132, 8, 8, 66⟩,
  ⟨484, 160, 8, 8, 68⟩,
  ⟨484, 164, 6, 10, 78⟩,
  ⟨484, 256, 8, 8, 40⟩,
  ⟨484, 260, 8, 8, 64⟩,
  ⟨484, 288, 8, 8, 66⟩,
  ⟨484, 292, 8, 8, 74⟩,
  ⟨484, 320, 8, 8, 68⟩,
  ⟨484, 324, 6, 10, 78⟩,
  ⟨485, 1, 8, 6, 46⟩,
  ⟨485, 4, 8, 4, 46⟩,
  ⟨485, 5, 6, 6, 76⟩,
  ⟨485, 32, 8, 6, 48⟩,
  ⟨485, 33, 6, 6, 76⟩,
  ⟨485, 36, 6, 6, 74⟩,
  ⟨485, 37, 6, 8, 90⟩,
  ⟨485, 64, 6, 8, 48⟩,
  ⟨485, 65, 6, 8, 74⟩,
  ⟨485, 68, 6, 8, 74⟩,
  ⟨485, 69, 6, 8, 90⟩,
  ⟨485, 128, 6, 8, 48⟩,
  ⟨485, 129, 6, 8, 74⟩,
  ⟨485, 132, 6, 8, 74⟩,
  ⟨485, 133, 6, 8, 90⟩,
  ⟨485, 160, 6, 8, 74⟩,
  ⟨485, 161, 6, 8, 90⟩,
  ⟨485, 164, 6, 8, 88⟩,
  ⟨485, 165, 6, 8, 96⟩,
  ⟨485, 256, 6, 8, 48⟩,
  ⟨485, 260, 6, 8, 74⟩,
  ⟨485, 288, 6, 8, 74⟩,
  ⟨485, 292, 6, 8, 88⟩,
  ⟨485, 320, 6, 8, 74⟩,
  ⟨485, 324, 6, 8, 90⟩]

theorem erdos1011PriceS10A5L9Range482Keys : erdos1011PriceS10A5L9Range482Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range482Domain 482 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range482Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range482Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range482 {R J : Nat}
    (hR : 482 ≤ R ∧ R < 486) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range482Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range482Keys erdos1011PriceS10A5L9Range482Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range482
