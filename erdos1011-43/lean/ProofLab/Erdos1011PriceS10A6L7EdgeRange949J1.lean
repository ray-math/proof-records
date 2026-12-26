import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange949J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (801 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange949J1Table : List Erdos1011PriceWitness := [
  ⟨949, 801, 4, 8, 98⟩,
  ⟨949, 804, 4, 8, 96⟩,
  ⟨949, 805, 4, 8, 100⟩,
  ⟨949, 896, 2, 10, 80⟩,
  ⟨949, 897, 2, 10, 86⟩,
  ⟨949, 900, 2, 10, 86⟩,
  ⟨949, 901, 2, 10, 88⟩,
  ⟨949, 912, 2, 10, 82⟩,
  ⟨949, 913, 2, 10, 84⟩,
  ⟨949, 916, 2, 10, 88⟩,
  ⟨949, 917, 0, 12, 88⟩,
  ⟨949, 928, 2, 10, 82⟩,
  ⟨949, 929, 2, 10, 88⟩,
  ⟨949, 932, 2, 10, 84⟩,
  ⟨949, 933, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange949J1Keys : erdos1011PriceS10A6L7EdgeRange949J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange949J1Domain 949 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange949J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange949J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange949J1 {R J : Nat}
    (hR : 949 ≤ R ∧ R < 950) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 801 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange949J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange949J1Keys erdos1011PriceS10A6L7EdgeRange949J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange949J1
