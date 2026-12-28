import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange62Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange62Table : List Erdos1011PriceWitness := [
  ⟨62, 2, 10, 8, 50⟩,
  ⟨62, 4, 10, 10, 50⟩,
  ⟨62, 8, 10, 10, 50⟩,
  ⟨62, 10, 8, 10, 80⟩,
  ⟨62, 16, 10, 10, 50⟩,
  ⟨62, 18, 8, 10, 80⟩,
  ⟨62, 20, 8, 10, 80⟩,
  ⟨62, 32, 10, 8, 50⟩,
  ⟨62, 34, 8, 10, 80⟩,
  ⟨62, 36, 8, 10, 80⟩,
  ⟨62, 40, 8, 10, 80⟩,
  ⟨62, 42, 8, 10, 92⟩,
  ⟨63, 1, 8, 6, 56⟩,
  ⟨63, 2, 8, 8, 56⟩,
  ⟨63, 4, 8, 8, 56⟩,
  ⟨63, 5, 8, 8, 90⟩,
  ⟨63, 8, 8, 8, 56⟩,
  ⟨63, 9, 8, 8, 90⟩,
  ⟨63, 10, 8, 10, 90⟩,
  ⟨63, 16, 8, 8, 56⟩,
  ⟨63, 17, 8, 8, 90⟩,
  ⟨63, 18, 8, 10, 90⟩,
  ⟨63, 20, 8, 10, 90⟩,
  ⟨63, 21, 8, 10, 110⟩,
  ⟨63, 32, 8, 6, 56⟩,
  ⟨63, 33, 8, 8, 90⟩,
  ⟨63, 34, 8, 8, 90⟩,
  ⟨63, 36, 8, 8, 90⟩,
  ⟨63, 37, 8, 10, 110⟩,
  ⟨63, 40, 8, 8, 90⟩,
  ⟨63, 41, 8, 10, 110⟩,
  ⟨63, 42, 8, 10, 110⟩,
  ⟨64, 64, 0, 12, 12⟩,
  ⟨65, 1, 10, 12, 28⟩,
  ⟨65, 64, 10, 12, 28⟩,
  ⟨66, 2, 10, 10, 24⟩,
  ⟨66, 64, 10, 10, 24⟩,
  ⟨66, 66, 0, 12, 24⟩,
  ⟨67, 1, 10, 12, 36⟩,
  ⟨67, 2, 10, 10, 40⟩,
  ⟨67, 64, 10, 10, 40⟩,
  ⟨67, 66, 10, 12, 50⟩,
  ⟨68, 4, 10, 12, 26⟩,
  ⟨68, 64, 10, 12, 26⟩,
  ⟨68, 68, 0, 12, 24⟩,
  ⟨69, 1, 10, 10, 36⟩,
  ⟨69, 4, 10, 10, 36⟩,
  ⟨69, 5, 10, 12, 48⟩,
  ⟨69, 64, 10, 12, 34⟩,
  ⟨69, 68, 10, 12, 46⟩,
  ⟨70, 2, 10, 10, 36⟩,
  ⟨70, 4, 10, 12, 34⟩,
  ⟨70, 64, 10, 10, 36⟩,
  ⟨70, 66, 10, 12, 48⟩,
  ⟨70, 68, 10, 12, 46⟩,
  ⟨71, 1, 10, 10, 44⟩,
  ⟨71, 2, 10, 10, 44⟩,
  ⟨71, 4, 10, 10, 44⟩,
  ⟨71, 5, 10, 12, 66⟩,
  ⟨71, 64, 10, 10, 44⟩,
  ⟨71, 66, 10, 12, 66⟩,
  ⟨71, 68, 10, 10, 66⟩,
  ⟨72, 8, 10, 12, 26⟩,
  ⟨72, 64, 10, 12, 26⟩,
  ⟨72, 72, 0, 12, 24⟩,
  ⟨73, 1, 10, 12, 38⟩,
  ⟨73, 8, 10, 10, 40⟩,
  ⟨73, 9, 10, 12, 48⟩,
  ⟨73, 64, 10, 12, 38⟩,
  ⟨73, 72, 10, 12, 48⟩,
  ⟨74, 2, 10, 10, 34⟩,
  ⟨74, 8, 10, 10, 34⟩,
  ⟨74, 10, 10, 10, 46⟩,
  ⟨74, 64, 10, 10, 34⟩,
  ⟨74, 66, 10, 10, 46⟩,
  ⟨74, 72, 8, 10, 44⟩,
  ⟨74, 74, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange62Keys : erdos1011PriceS10A6L7EdgeRange62Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange62Domain 62 13 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange62Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange62Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange62 {R J : Nat}
    (hR : 62 ≤ R ∧ R < 75) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange62Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange62Keys erdos1011PriceS10A6L7EdgeRange62Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange62
