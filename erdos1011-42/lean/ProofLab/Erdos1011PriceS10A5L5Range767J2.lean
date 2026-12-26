import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range767J2Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (714 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range767J2Table : List Erdos1011PriceWitness := [
  ⟨767, 714, 2, 10, 112⟩,
  ⟨767, 720, 3, 8, 99⟩,
  ⟨767, 722, 2, 10, 112⟩,
  ⟨767, 724, 2, 10, 112⟩,
  ⟨767, 736, 2, 8, 94⟩,
  ⟨767, 737, 0, 10, 104⟩,
  ⟨767, 738, 0, 10, 104⟩,
  ⟨767, 740, 0, 10, 104⟩,
  ⟨767, 744, 0, 10, 104⟩,
  ⟨767, 752, 0, 10, 104⟩]

theorem erdos1011PriceS10A5L5Range767J2Keys : erdos1011PriceS10A5L5Range767J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range767J2Domain 767 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range767J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range767J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range767J2 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 768) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 714 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range767J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range767J2Keys erdos1011PriceS10A5L5Range767J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range767J2
