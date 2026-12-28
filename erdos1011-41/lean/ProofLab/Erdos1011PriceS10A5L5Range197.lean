import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range197Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range197Table : List Erdos1011PriceWitness := [
  ⟨197, 1, 10, 8, 40⟩,
  ⟨197, 4, 10, 8, 40⟩,
  ⟨197, 5, 10, 10, 60⟩,
  ⟨197, 64, 10, 10, 40⟩,
  ⟨197, 65, 10, 10, 60⟩,
  ⟨197, 68, 10, 10, 60⟩,
  ⟨197, 69, 10, 10, 60⟩,
  ⟨197, 128, 10, 10, 40⟩,
  ⟨197, 129, 10, 10, 60⟩,
  ⟨197, 132, 10, 10, 60⟩,
  ⟨197, 133, 10, 10, 60⟩,
  ⟨197, 192, 8, 10, 56⟩,
  ⟨197, 193, 8, 10, 56⟩,
  ⟨197, 196, 8, 10, 56⟩,
  ⟨197, 197, 0, 10, 40⟩,
  ⟨198, 2, 10, 10, 40⟩,
  ⟨198, 4, 10, 10, 40⟩,
  ⟨198, 64, 10, 10, 40⟩,
  ⟨198, 66, 10, 10, 60⟩,
  ⟨198, 68, 10, 10, 60⟩,
  ⟨198, 128, 10, 10, 40⟩,
  ⟨198, 130, 10, 10, 60⟩,
  ⟨198, 132, 10, 10, 60⟩,
  ⟨198, 192, 8, 10, 60⟩,
  ⟨198, 194, 8, 10, 58⟩,
  ⟨198, 196, 8, 10, 58⟩,
  ⟨199, 1, 10, 8, 50⟩,
  ⟨199, 2, 10, 10, 50⟩,
  ⟨199, 4, 10, 8, 50⟩,
  ⟨199, 5, 8, 10, 80⟩,
  ⟨199, 64, 10, 10, 50⟩,
  ⟨199, 65, 8, 10, 78⟩,
  ⟨199, 66, 8, 10, 76⟩,
  ⟨199, 68, 8, 10, 78⟩,
  ⟨199, 69, 8, 10, 86⟩,
  ⟨199, 128, 10, 10, 50⟩,
  ⟨199, 129, 8, 10, 78⟩,
  ⟨199, 130, 8, 10, 76⟩,
  ⟨199, 132, 8, 10, 78⟩,
  ⟨199, 133, 8, 10, 86⟩,
  ⟨199, 192, 8, 10, 76⟩,
  ⟨199, 193, 8, 10, 84⟩,
  ⟨199, 194, 8, 10, 82⟩,
  ⟨199, 196, 8, 10, 84⟩,
  ⟨199, 197, 8, 10, 76⟩,
  ⟨200, 8, 10, 10, 30⟩,
  ⟨200, 64, 10, 10, 30⟩,
  ⟨200, 72, 10, 10, 40⟩,
  ⟨200, 128, 10, 10, 30⟩,
  ⟨200, 136, 10, 10, 40⟩,
  ⟨200, 192, 8, 10, 40⟩,
  ⟨200, 200, 0, 10, 30⟩,
  ⟨201, 1, 10, 8, 40⟩,
  ⟨201, 8, 10, 8, 40⟩,
  ⟨201, 9, 10, 10, 60⟩,
  ⟨201, 64, 10, 10, 40⟩,
  ⟨201, 65, 10, 10, 60⟩,
  ⟨201, 72, 10, 10, 60⟩,
  ⟨201, 73, 10, 10, 60⟩,
  ⟨201, 128, 10, 10, 40⟩,
  ⟨201, 129, 10, 10, 60⟩,
  ⟨201, 136, 10, 10, 60⟩,
  ⟨201, 137, 10, 10, 60⟩,
  ⟨201, 192, 8, 10, 56⟩,
  ⟨201, 193, 8, 10, 56⟩,
  ⟨201, 200, 8, 10, 56⟩,
  ⟨201, 201, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range197Keys : erdos1011PriceS10A5L5Range197Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range197Domain 197 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range197Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range197Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range197 {R J : Nat}
    (hR : 197 ≤ R ∧ R < 202) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range197Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range197Keys erdos1011PriceS10A5L5Range197Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range197
