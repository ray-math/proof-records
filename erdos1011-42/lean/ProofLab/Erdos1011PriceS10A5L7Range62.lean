import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range62Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range62Table : List Erdos1011PriceWitness := [
  ⟨62, 2, 10, 8, 50⟩,
  ⟨62, 4, 10, 10, 50⟩,
  ⟨62, 8, 10, 10, 50⟩,
  ⟨62, 10, 8, 10, 78⟩,
  ⟨62, 16, 10, 10, 50⟩,
  ⟨62, 18, 8, 10, 78⟩,
  ⟨62, 20, 8, 10, 76⟩,
  ⟨62, 32, 10, 8, 50⟩,
  ⟨62, 34, 8, 10, 80⟩,
  ⟨62, 36, 8, 10, 78⟩,
  ⟨62, 40, 8, 10, 78⟩,
  ⟨62, 42, 8, 10, 86⟩,
  ⟨63, 1, 8, 6, 56⟩,
  ⟨63, 2, 8, 8, 56⟩,
  ⟨63, 4, 8, 8, 56⟩,
  ⟨63, 5, 8, 8, 90⟩,
  ⟨63, 8, 8, 8, 56⟩,
  ⟨63, 9, 8, 8, 90⟩,
  ⟨63, 10, 8, 10, 88⟩,
  ⟨63, 16, 8, 8, 56⟩,
  ⟨63, 17, 8, 8, 90⟩,
  ⟨63, 18, 8, 10, 88⟩,
  ⟨63, 20, 8, 10, 88⟩,
  ⟨63, 21, 8, 10, 106⟩,
  ⟨63, 32, 8, 6, 56⟩,
  ⟨63, 33, 8, 8, 90⟩,
  ⟨63, 34, 8, 8, 90⟩,
  ⟨63, 36, 8, 8, 90⟩,
  ⟨63, 37, 8, 10, 108⟩,
  ⟨63, 40, 8, 8, 90⟩,
  ⟨63, 41, 8, 10, 108⟩,
  ⟨63, 42, 8, 10, 106⟩,
  ⟨64, 64, 0, 10, 10⟩,
  ⟨65, 1, 10, 10, 20⟩,
  ⟨65, 64, 10, 10, 20⟩,
  ⟨66, 2, 10, 10, 20⟩,
  ⟨66, 64, 10, 10, 20⟩,
  ⟨66, 66, 0, 10, 20⟩,
  ⟨67, 1, 10, 10, 30⟩,
  ⟨67, 2, 10, 10, 30⟩,
  ⟨67, 64, 10, 10, 30⟩,
  ⟨67, 66, 10, 10, 40⟩,
  ⟨68, 4, 10, 10, 20⟩,
  ⟨68, 64, 10, 10, 20⟩,
  ⟨68, 68, 0, 10, 20⟩,
  ⟨69, 1, 10, 10, 30⟩,
  ⟨69, 4, 10, 10, 30⟩,
  ⟨69, 5, 10, 10, 40⟩,
  ⟨69, 64, 10, 10, 30⟩,
  ⟨69, 68, 10, 10, 40⟩,
  ⟨70, 2, 10, 10, 30⟩,
  ⟨70, 4, 10, 10, 30⟩,
  ⟨70, 64, 10, 10, 30⟩,
  ⟨70, 66, 10, 10, 40⟩,
  ⟨70, 68, 10, 10, 40⟩,
  ⟨71, 1, 10, 10, 40⟩,
  ⟨71, 2, 10, 10, 40⟩,
  ⟨71, 4, 10, 10, 40⟩,
  ⟨71, 5, 10, 10, 60⟩,
  ⟨71, 64, 10, 10, 40⟩,
  ⟨71, 66, 10, 10, 60⟩,
  ⟨71, 68, 10, 10, 60⟩,
  ⟨72, 8, 10, 10, 20⟩,
  ⟨72, 64, 10, 10, 20⟩,
  ⟨72, 72, 0, 10, 20⟩,
  ⟨73, 1, 10, 10, 30⟩,
  ⟨73, 8, 10, 10, 30⟩,
  ⟨73, 9, 10, 10, 40⟩,
  ⟨73, 64, 10, 10, 30⟩,
  ⟨73, 72, 10, 10, 40⟩,
  ⟨74, 2, 10, 10, 30⟩,
  ⟨74, 8, 10, 10, 30⟩,
  ⟨74, 10, 10, 10, 40⟩,
  ⟨74, 64, 10, 10, 30⟩,
  ⟨74, 66, 10, 10, 40⟩,
  ⟨74, 72, 8, 10, 40⟩,
  ⟨74, 74, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L7Range62Keys : erdos1011PriceS10A5L7Range62Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range62Domain 62 13 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range62Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range62Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range62 {R J : Nat}
    (hR : 62 ≤ R ∧ R < 75) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range62Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range62Keys erdos1011PriceS10A5L7Range62Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range62
