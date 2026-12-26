import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1015J2Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (933 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1015J2Table : List Erdos1011PriceWitness := [
  ⟨1015, 933, 1, 10, 106⟩,
  ⟨1015, 960, 2, 8, 86⟩,
  ⟨1015, 962, 2, 10, 98⟩,
  ⟨1015, 964, 2, 8, 98⟩,
  ⟨1015, 976, 2, 8, 100⟩,
  ⟨1015, 978, 1, 10, 106⟩,
  ⟨1015, 980, 1, 10, 107⟩]

theorem erdos1011PriceS10A6L7EdgeRange1015J2Keys : erdos1011PriceS10A6L7EdgeRange1015J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1015J2Domain 1015 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1015J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1015J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1015J2 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 933 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1015J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1015J2Keys erdos1011PriceS10A6L7EdgeRange1015J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1015J2
