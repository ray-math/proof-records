import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range486Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range486Table : List Erdos1011PriceWitness := [
  ⟨486, 2, 8, 6, 46⟩,
  ⟨486, 4, 6, 6, 48⟩,
  ⟨486, 32, 6, 6, 48⟩,
  ⟨486, 34, 6, 6, 74⟩,
  ⟨486, 36, 6, 8, 72⟩,
  ⟨486, 64, 6, 8, 46⟩,
  ⟨486, 66, 6, 8, 72⟩,
  ⟨486, 68, 6, 8, 72⟩,
  ⟨486, 128, 6, 8, 46⟩,
  ⟨486, 130, 6, 8, 72⟩,
  ⟨486, 132, 6, 8, 72⟩,
  ⟨486, 160, 6, 8, 72⟩,
  ⟨486, 162, 6, 8, 88⟩,
  ⟨486, 164, 6, 8, 88⟩,
  ⟨486, 256, 8, 6, 46⟩,
  ⟨486, 258, 6, 6, 76⟩,
  ⟨486, 260, 6, 6, 74⟩,
  ⟨486, 288, 6, 6, 74⟩,
  ⟨486, 290, 6, 8, 90⟩,
  ⟨486, 292, 6, 8, 86⟩,
  ⟨486, 320, 6, 8, 72⟩,
  ⟨486, 322, 6, 8, 90⟩,
  ⟨486, 324, 6, 8, 88⟩,
  ⟨487, 1, 6, 6, 42⟩,
  ⟨487, 2, 6, 6, 42⟩,
  ⟨487, 4, 6, 4, 42⟩,
  ⟨487, 5, 4, 6, 72⟩,
  ⟨487, 32, 6, 4, 42⟩,
  ⟨487, 33, 4, 6, 72⟩,
  ⟨487, 34, 4, 6, 72⟩,
  ⟨487, 36, 4, 6, 72⟩,
  ⟨487, 37, 4, 6, 88⟩,
  ⟨487, 64, 6, 6, 42⟩,
  ⟨487, 65, 4, 6, 72⟩,
  ⟨487, 66, 4, 6, 72⟩,
  ⟨487, 68, 4, 6, 72⟩,
  ⟨487, 69, 4, 8, 88⟩,
  ⟨487, 128, 6, 6, 42⟩,
  ⟨487, 129, 4, 6, 72⟩,
  ⟨487, 130, 4, 6, 72⟩,
  ⟨487, 132, 4, 6, 72⟩,
  ⟨487, 133, 4, 8, 88⟩,
  ⟨487, 160, 4, 6, 72⟩,
  ⟨487, 161, 4, 8, 88⟩,
  ⟨487, 162, 4, 8, 88⟩,
  ⟨487, 164, 4, 6, 88⟩,
  ⟨487, 165, 4, 8, 98⟩,
  ⟨487, 256, 6, 6, 42⟩,
  ⟨487, 258, 4, 6, 72⟩,
  ⟨487, 260, 4, 6, 72⟩,
  ⟨487, 288, 4, 6, 72⟩,
  ⟨487, 290, 4, 8, 88⟩,
  ⟨487, 292, 4, 6, 88⟩,
  ⟨487, 320, 4, 6, 72⟩,
  ⟨487, 322, 4, 8, 88⟩,
  ⟨487, 324, 4, 8, 88⟩,
  ⟨488, 8, 8, 6, 42⟩,
  ⟨488, 32, 8, 6, 44⟩,
  ⟨488, 40, 8, 8, 68⟩,
  ⟨488, 64, 8, 8, 44⟩,
  ⟨488, 72, 8, 8, 68⟩,
  ⟨488, 128, 8, 8, 44⟩,
  ⟨488, 136, 8, 8, 68⟩,
  ⟨488, 160, 8, 8, 70⟩,
  ⟨488, 168, 8, 10, 80⟩,
  ⟨488, 256, 8, 8, 44⟩,
  ⟨488, 264, 8, 8, 68⟩,
  ⟨488, 288, 8, 8, 68⟩,
  ⟨488, 296, 8, 8, 78⟩,
  ⟨488, 320, 8, 10, 70⟩,
  ⟨488, 328, 8, 10, 80⟩]

theorem erdos1011PriceS10A5L9Range486Keys : erdos1011PriceS10A5L9Range486Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range486Domain 486 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range486Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range486Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range486 {R J : Nat}
    (hR : 486 ≤ R ∧ R < 489) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range486Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range486Keys erdos1011PriceS10A5L9Range486Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range486
