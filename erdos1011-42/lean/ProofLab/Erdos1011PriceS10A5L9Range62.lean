import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range62Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range62Table : List Erdos1011PriceWitness := [
  ⟨62, 2, 8, 6, 40⟩,
  ⟨62, 4, 8, 8, 40⟩,
  ⟨62, 8, 8, 8, 40⟩,
  ⟨62, 10, 8, 8, 66⟩,
  ⟨62, 16, 8, 8, 40⟩,
  ⟨62, 18, 8, 8, 66⟩,
  ⟨62, 20, 6, 10, 66⟩,
  ⟨62, 32, 8, 6, 40⟩,
  ⟨62, 34, 8, 8, 64⟩,
  ⟨62, 36, 8, 8, 66⟩,
  ⟨62, 40, 8, 8, 66⟩,
  ⟨62, 42, 6, 10, 78⟩,
  ⟨63, 1, 6, 6, 44⟩,
  ⟨63, 2, 6, 6, 44⟩,
  ⟨63, 4, 6, 6, 44⟩,
  ⟨63, 5, 6, 8, 70⟩,
  ⟨63, 8, 6, 6, 44⟩,
  ⟨63, 9, 6, 8, 70⟩,
  ⟨63, 10, 6, 8, 70⟩,
  ⟨63, 16, 6, 6, 44⟩,
  ⟨63, 17, 6, 8, 70⟩,
  ⟨63, 18, 6, 8, 70⟩,
  ⟨63, 20, 6, 8, 70⟩,
  ⟨63, 21, 6, 8, 88⟩,
  ⟨63, 32, 6, 6, 44⟩,
  ⟨63, 33, 6, 6, 70⟩,
  ⟨63, 34, 6, 8, 70⟩,
  ⟨63, 36, 6, 8, 70⟩,
  ⟨63, 37, 6, 8, 86⟩,
  ⟨63, 40, 6, 8, 70⟩,
  ⟨63, 41, 6, 8, 86⟩,
  ⟨63, 42, 6, 8, 88⟩,
  ⟨64, 64, 0, 10, 10⟩,
  ⟨65, 1, 10, 10, 20⟩,
  ⟨65, 64, 10, 10, 20⟩,
  ⟨65, 65, 0, 10, 20⟩,
  ⟨66, 2, 10, 10, 20⟩,
  ⟨66, 64, 10, 10, 20⟩,
  ⟨66, 66, 0, 10, 20⟩,
  ⟨67, 1, 10, 10, 30⟩,
  ⟨67, 2, 10, 10, 30⟩,
  ⟨67, 64, 10, 8, 30⟩,
  ⟨67, 65, 8, 10, 40⟩,
  ⟨67, 66, 10, 10, 40⟩,
  ⟨68, 4, 10, 10, 20⟩,
  ⟨68, 64, 10, 10, 20⟩,
  ⟨68, 68, 0, 10, 20⟩,
  ⟨69, 1, 8, 8, 30⟩,
  ⟨69, 4, 10, 8, 28⟩,
  ⟨69, 5, 8, 10, 40⟩,
  ⟨69, 64, 8, 10, 28⟩,
  ⟨69, 65, 8, 10, 36⟩,
  ⟨69, 68, 8, 10, 38⟩,
  ⟨69, 69, 0, 10, 30⟩,
  ⟨70, 2, 8, 10, 30⟩,
  ⟨70, 4, 8, 10, 30⟩,
  ⟨70, 64, 10, 8, 28⟩,
  ⟨70, 66, 8, 10, 40⟩,
  ⟨70, 68, 8, 10, 40⟩,
  ⟨71, 1, 8, 8, 38⟩,
  ⟨71, 2, 8, 10, 36⟩,
  ⟨71, 4, 8, 8, 38⟩,
  ⟨71, 5, 8, 10, 56⟩,
  ⟨71, 64, 8, 8, 38⟩,
  ⟨71, 65, 8, 8, 54⟩,
  ⟨71, 66, 8, 10, 54⟩,
  ⟨71, 68, 8, 8, 56⟩,
  ⟨71, 69, 8, 10, 58⟩,
  ⟨72, 8, 10, 10, 20⟩,
  ⟨72, 64, 10, 10, 20⟩,
  ⟨72, 72, 0, 10, 20⟩,
  ⟨73, 1, 10, 10, 30⟩,
  ⟨73, 8, 10, 10, 30⟩,
  ⟨73, 9, 8, 10, 40⟩,
  ⟨73, 64, 10, 10, 30⟩,
  ⟨73, 65, 8, 10, 40⟩,
  ⟨73, 72, 8, 10, 40⟩,
  ⟨73, 73, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L9Range62Keys : erdos1011PriceS10A5L9Range62Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range62Domain 62 12 := by decide +kernel

theorem erdos1011PriceS10A5L9Range62Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range62Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range62 {R J : Nat}
    (hR : 62 ≤ R ∧ R < 74) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range62Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range62Keys erdos1011PriceS10A5L9Range62Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range62
