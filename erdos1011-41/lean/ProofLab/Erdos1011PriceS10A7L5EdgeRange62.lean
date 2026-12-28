import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange62Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange62Table : List Erdos1011PriceWitness := [
  ⟨62, 2, 10, 8, 56⟩,
  ⟨62, 4, 10, 10, 56⟩,
  ⟨62, 8, 10, 10, 56⟩,
  ⟨62, 10, 10, 10, 88⟩,
  ⟨62, 16, 10, 8, 56⟩,
  ⟨62, 18, 10, 10, 88⟩,
  ⟨62, 20, 10, 10, 88⟩,
  ⟨62, 32, 10, 10, 56⟩,
  ⟨62, 34, 10, 10, 88⟩,
  ⟨62, 36, 10, 12, 88⟩,
  ⟨62, 40, 10, 12, 88⟩,
  ⟨62, 42, 10, 12, 102⟩,
  ⟨62, 48, 10, 10, 88⟩,
  ⟨62, 50, 10, 12, 102⟩,
  ⟨62, 52, 10, 12, 102⟩,
  ⟨63, 1, 8, 8, 60⟩,
  ⟨63, 2, 8, 8, 60⟩,
  ⟨63, 4, 8, 8, 60⟩,
  ⟨63, 5, 8, 10, 94⟩,
  ⟨63, 8, 8, 8, 60⟩,
  ⟨63, 9, 8, 10, 94⟩,
  ⟨63, 10, 8, 10, 94⟩,
  ⟨63, 16, 8, 8, 60⟩,
  ⟨63, 18, 8, 10, 94⟩,
  ⟨63, 20, 8, 10, 94⟩,
  ⟨63, 32, 8, 8, 60⟩,
  ⟨63, 33, 8, 10, 94⟩,
  ⟨63, 34, 8, 10, 94⟩,
  ⟨63, 36, 8, 10, 94⟩,
  ⟨63, 37, 8, 12, 116⟩,
  ⟨63, 40, 8, 10, 94⟩,
  ⟨63, 41, 8, 12, 116⟩,
  ⟨63, 42, 8, 12, 116⟩,
  ⟨63, 48, 8, 10, 94⟩,
  ⟨63, 50, 8, 12, 116⟩,
  ⟨63, 52, 8, 12, 116⟩,
  ⟨64, 64, 0, 14, 14⟩,
  ⟨65, 1, 10, 12, 66⟩,
  ⟨65, 64, 10, 14, 28⟩,
  ⟨65, 65, 0, 14, 28⟩,
  ⟨66, 2, 10, 12, 66⟩,
  ⟨66, 64, 10, 14, 28⟩,
  ⟨66, 66, 0, 14, 28⟩,
  ⟨67, 1, 10, 12, 54⟩,
  ⟨67, 2, 10, 12, 54⟩,
  ⟨67, 64, 10, 12, 42⟩,
  ⟨67, 65, 10, 14, 52⟩,
  ⟨67, 66, 10, 14, 52⟩,
  ⟨68, 4, 10, 12, 66⟩,
  ⟨68, 64, 10, 14, 28⟩,
  ⟨68, 68, 0, 14, 28⟩,
  ⟨69, 1, 10, 10, 64⟩,
  ⟨69, 4, 10, 10, 64⟩,
  ⟨69, 5, 10, 12, 74⟩,
  ⟨69, 64, 10, 14, 38⟩,
  ⟨69, 65, 10, 14, 50⟩,
  ⟨69, 68, 10, 14, 50⟩,
  ⟨69, 69, 0, 14, 42⟩,
  ⟨70, 2, 10, 12, 54⟩,
  ⟨70, 4, 10, 12, 54⟩,
  ⟨70, 64, 10, 12, 42⟩,
  ⟨70, 66, 10, 14, 52⟩,
  ⟨70, 68, 10, 14, 52⟩,
  ⟨71, 1, 10, 10, 52⟩,
  ⟨71, 2, 10, 12, 50⟩,
  ⟨71, 4, 10, 10, 52⟩,
  ⟨71, 5, 10, 12, 72⟩,
  ⟨71, 64, 10, 12, 50⟩,
  ⟨71, 65, 10, 12, 72⟩,
  ⟨71, 66, 10, 12, 72⟩,
  ⟨71, 68, 10, 12, 72⟩,
  ⟨71, 69, 10, 12, 76⟩,
  ⟨72, 8, 10, 12, 66⟩,
  ⟨72, 64, 10, 14, 28⟩,
  ⟨72, 72, 0, 14, 28⟩]

theorem erdos1011PriceS10A7L5EdgeRange62Keys : erdos1011PriceS10A7L5EdgeRange62Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange62Domain 62 11 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange62Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange62Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange62 {R J : Nat}
    (hR : 62 ≤ R ∧ R < 73) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange62Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange62Keys erdos1011PriceS10A7L5EdgeRange62Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange62
