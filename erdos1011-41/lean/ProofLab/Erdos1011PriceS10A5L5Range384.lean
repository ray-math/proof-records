import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range384Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range384Table : List Erdos1011PriceWitness := [
  ⟨384, 128, 10, 10, 20⟩,
  ⟨384, 256, 10, 10, 20⟩,
  ⟨384, 384, 0, 10, 20⟩,
  ⟨385, 1, 10, 10, 30⟩,
  ⟨385, 128, 10, 10, 30⟩,
  ⟨385, 129, 10, 10, 40⟩,
  ⟨385, 256, 10, 10, 30⟩,
  ⟨385, 257, 10, 10, 40⟩,
  ⟨385, 384, 8, 10, 40⟩,
  ⟨385, 385, 0, 10, 30⟩,
  ⟨386, 2, 10, 10, 30⟩,
  ⟨386, 128, 10, 10, 30⟩,
  ⟨386, 130, 10, 10, 40⟩,
  ⟨386, 256, 10, 10, 30⟩,
  ⟨386, 258, 10, 10, 40⟩,
  ⟨386, 384, 8, 10, 40⟩,
  ⟨386, 386, 0, 10, 30⟩,
  ⟨387, 1, 10, 10, 40⟩,
  ⟨387, 2, 10, 10, 40⟩,
  ⟨387, 128, 10, 10, 40⟩,
  ⟨387, 129, 10, 10, 60⟩,
  ⟨387, 130, 10, 10, 60⟩,
  ⟨387, 256, 10, 10, 40⟩,
  ⟨387, 257, 10, 10, 60⟩,
  ⟨387, 258, 10, 10, 60⟩,
  ⟨387, 384, 8, 10, 60⟩,
  ⟨387, 385, 8, 10, 58⟩,
  ⟨387, 386, 8, 10, 58⟩,
  ⟨388, 4, 10, 10, 30⟩,
  ⟨388, 128, 10, 10, 30⟩,
  ⟨388, 132, 10, 10, 40⟩,
  ⟨388, 256, 10, 10, 30⟩,
  ⟨388, 260, 10, 10, 40⟩,
  ⟨388, 384, 8, 10, 40⟩,
  ⟨388, 388, 0, 10, 30⟩,
  ⟨389, 1, 10, 8, 40⟩,
  ⟨389, 4, 10, 8, 40⟩,
  ⟨389, 5, 10, 10, 60⟩,
  ⟨389, 128, 10, 10, 40⟩,
  ⟨389, 129, 10, 10, 60⟩,
  ⟨389, 132, 10, 10, 60⟩,
  ⟨389, 133, 10, 10, 60⟩,
  ⟨389, 256, 10, 10, 40⟩,
  ⟨389, 257, 10, 10, 60⟩,
  ⟨389, 260, 10, 10, 60⟩,
  ⟨389, 261, 10, 10, 60⟩,
  ⟨389, 384, 8, 10, 56⟩,
  ⟨389, 385, 8, 10, 56⟩,
  ⟨389, 388, 8, 10, 56⟩,
  ⟨389, 389, 0, 10, 40⟩,
  ⟨390, 2, 10, 10, 40⟩,
  ⟨390, 4, 10, 10, 40⟩,
  ⟨390, 128, 10, 10, 40⟩,
  ⟨390, 130, 10, 10, 60⟩,
  ⟨390, 132, 10, 10, 60⟩,
  ⟨390, 256, 10, 10, 40⟩,
  ⟨390, 258, 10, 10, 60⟩,
  ⟨390, 260, 10, 10, 60⟩,
  ⟨390, 384, 8, 10, 60⟩,
  ⟨390, 386, 8, 10, 58⟩,
  ⟨390, 388, 8, 10, 58⟩,
  ⟨391, 1, 10, 8, 50⟩,
  ⟨391, 2, 10, 10, 50⟩,
  ⟨391, 4, 10, 8, 50⟩,
  ⟨391, 5, 8, 10, 80⟩,
  ⟨391, 128, 10, 10, 50⟩,
  ⟨391, 129, 8, 10, 78⟩,
  ⟨391, 130, 8, 10, 76⟩,
  ⟨391, 132, 8, 10, 78⟩,
  ⟨391, 133, 8, 10, 86⟩,
  ⟨391, 256, 10, 10, 50⟩,
  ⟨391, 257, 8, 10, 78⟩,
  ⟨391, 258, 8, 10, 76⟩,
  ⟨391, 260, 8, 10, 78⟩,
  ⟨391, 261, 8, 10, 86⟩,
  ⟨391, 384, 8, 10, 76⟩,
  ⟨391, 385, 8, 10, 84⟩,
  ⟨391, 386, 8, 10, 82⟩,
  ⟨391, 388, 8, 10, 84⟩,
  ⟨391, 389, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L5Range384Keys : erdos1011PriceS10A5L5Range384Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range384Domain 384 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range384Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range384Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range384 {R J : Nat}
    (hR : 384 ≤ R ∧ R < 392) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range384Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range384Keys erdos1011PriceS10A5L5Range384Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range384
