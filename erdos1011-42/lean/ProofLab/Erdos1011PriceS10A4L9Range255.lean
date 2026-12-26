import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range255Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range255Table : List Erdos1011PriceWitness := [
  ⟨255, 1, 4, 2, 44⟩,
  ⟨255, 2, 4, 4, 44⟩,
  ⟨255, 4, 4, 4, 44⟩,
  ⟨255, 5, 4, 4, 70⟩,
  ⟨255, 8, 4, 4, 44⟩,
  ⟨255, 9, 4, 4, 70⟩,
  ⟨255, 10, 4, 6, 70⟩,
  ⟨255, 16, 4, 4, 44⟩,
  ⟨255, 17, 4, 4, 70⟩,
  ⟨255, 18, 4, 6, 70⟩,
  ⟨255, 20, 4, 6, 70⟩,
  ⟨255, 21, 4, 6, 90⟩,
  ⟨255, 32, 4, 4, 44⟩,
  ⟨255, 33, 4, 4, 70⟩,
  ⟨255, 34, 4, 6, 70⟩,
  ⟨255, 36, 4, 6, 70⟩,
  ⟨255, 37, 4, 6, 90⟩,
  ⟨255, 40, 4, 6, 70⟩,
  ⟨255, 41, 4, 6, 90⟩,
  ⟨255, 42, 4, 8, 90⟩,
  ⟨255, 64, 4, 4, 44⟩,
  ⟨255, 65, 4, 4, 70⟩,
  ⟨255, 66, 4, 6, 70⟩,
  ⟨255, 68, 4, 6, 70⟩,
  ⟨255, 69, 4, 6, 90⟩,
  ⟨255, 72, 4, 6, 70⟩,
  ⟨255, 73, 4, 6, 90⟩,
  ⟨255, 74, 3, 8, 90⟩,
  ⟨255, 80, 4, 6, 70⟩,
  ⟨255, 81, 4, 6, 90⟩,
  ⟨255, 82, 3, 8, 90⟩,
  ⟨255, 84, 4, 8, 90⟩,
  ⟨255, 85, 3, 8, 102⟩,
  ⟨255, 128, 4, 2, 44⟩,
  ⟨255, 129, 4, 4, 70⟩,
  ⟨255, 130, 4, 4, 70⟩,
  ⟨255, 132, 4, 4, 70⟩,
  ⟨255, 133, 4, 6, 90⟩,
  ⟨255, 136, 4, 4, 70⟩,
  ⟨255, 137, 4, 6, 90⟩,
  ⟨255, 138, 4, 6, 90⟩,
  ⟨255, 144, 4, 4, 70⟩,
  ⟨255, 145, 4, 6, 90⟩,
  ⟨255, 146, 4, 6, 90⟩,
  ⟨255, 148, 4, 6, 90⟩,
  ⟨255, 149, 4, 8, 104⟩,
  ⟨255, 160, 4, 4, 70⟩,
  ⟨255, 161, 4, 6, 90⟩,
  ⟨255, 162, 4, 6, 90⟩,
  ⟨255, 164, 4, 6, 90⟩,
  ⟨255, 165, 4, 8, 104⟩,
  ⟨255, 168, 4, 6, 90⟩,
  ⟨255, 169, 4, 8, 104⟩,
  ⟨255, 170, 3, 8, 102⟩,
  ⟨256, 256, 0, 8, 8⟩,
  ⟨257, 1, 8, 8, 16⟩,
  ⟨257, 256, 8, 8, 16⟩,
  ⟨258, 2, 8, 8, 16⟩,
  ⟨258, 256, 8, 8, 16⟩,
  ⟨258, 258, 0, 8, 16⟩,
  ⟨259, 1, 8, 8, 24⟩,
  ⟨259, 2, 8, 8, 24⟩,
  ⟨259, 256, 8, 8, 24⟩,
  ⟨259, 258, 8, 8, 32⟩,
  ⟨260, 4, 8, 8, 16⟩,
  ⟨260, 256, 8, 8, 16⟩,
  ⟨260, 260, 0, 8, 16⟩,
  ⟨261, 1, 8, 8, 24⟩,
  ⟨261, 4, 8, 8, 24⟩,
  ⟨261, 5, 8, 8, 32⟩,
  ⟨261, 256, 8, 8, 24⟩,
  ⟨261, 260, 8, 8, 32⟩,
  ⟨262, 2, 8, 8, 24⟩,
  ⟨262, 4, 8, 8, 24⟩,
  ⟨262, 256, 8, 8, 24⟩,
  ⟨262, 258, 8, 8, 32⟩,
  ⟨262, 260, 8, 8, 32⟩]

theorem erdos1011PriceS10A4L9Range255Keys : erdos1011PriceS10A4L9Range255Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range255Domain 255 8 := by decide +kernel

theorem erdos1011PriceS10A4L9Range255Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range255Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range255 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 263) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range255Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range255Keys erdos1011PriceS10A4L9Range255Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range255
