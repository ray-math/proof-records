import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range895J2Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (842 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range895J2Table : List Erdos1011PriceWitness := [
  ⟨895, 842, 2, 10, 112⟩,
  ⟨895, 848, 3, 8, 99⟩,
  ⟨895, 850, 2, 10, 112⟩,
  ⟨895, 852, 2, 10, 112⟩,
  ⟨895, 864, 2, 8, 94⟩,
  ⟨895, 865, 0, 10, 104⟩,
  ⟨895, 866, 0, 10, 104⟩,
  ⟨895, 868, 0, 10, 104⟩,
  ⟨895, 872, 0, 10, 104⟩,
  ⟨895, 880, 0, 10, 104⟩]

theorem erdos1011PriceS10A5L5Range895J2Keys : erdos1011PriceS10A5L5Range895J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range895J2Domain 895 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range895J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range895J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range895J2 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 842 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range895J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range895J2Keys erdos1011PriceS10A5L5Range895J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range895J2
