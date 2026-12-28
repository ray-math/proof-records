import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange197Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange197Table : List Erdos1011PriceWitness := [
  ⟨197, 1, 10, 8, 48⟩,
  ⟨197, 4, 10, 8, 48⟩,
  ⟨197, 5, 10, 10, 68⟩,
  ⟨197, 64, 10, 12, 46⟩,
  ⟨197, 65, 10, 12, 68⟩,
  ⟨197, 68, 10, 12, 68⟩,
  ⟨197, 69, 10, 12, 70⟩,
  ⟨197, 128, 10, 12, 46⟩,
  ⟨197, 129, 10, 12, 68⟩,
  ⟨197, 132, 10, 12, 68⟩,
  ⟨197, 133, 10, 12, 70⟩,
  ⟨197, 192, 8, 12, 60⟩,
  ⟨197, 193, 8, 12, 62⟩,
  ⟨197, 196, 8, 12, 62⟩,
  ⟨197, 197, 0, 12, 48⟩,
  ⟨198, 2, 10, 10, 44⟩,
  ⟨198, 4, 10, 10, 44⟩,
  ⟨198, 64, 10, 10, 44⟩,
  ⟨198, 66, 10, 12, 66⟩,
  ⟨198, 68, 10, 12, 66⟩,
  ⟨198, 128, 10, 10, 44⟩,
  ⟨198, 130, 10, 12, 66⟩,
  ⟨198, 132, 10, 12, 66⟩,
  ⟨198, 192, 8, 12, 64⟩,
  ⟨198, 194, 8, 12, 64⟩,
  ⟨198, 196, 8, 12, 64⟩,
  ⟨199, 1, 10, 8, 50⟩,
  ⟨199, 2, 10, 10, 50⟩,
  ⟨199, 4, 10, 8, 50⟩,
  ⟨199, 5, 8, 10, 80⟩,
  ⟨199, 64, 10, 10, 50⟩,
  ⟨199, 65, 8, 10, 80⟩,
  ⟨199, 66, 8, 10, 80⟩,
  ⟨199, 68, 8, 10, 80⟩,
  ⟨199, 69, 8, 10, 92⟩,
  ⟨199, 128, 10, 10, 50⟩,
  ⟨199, 129, 8, 10, 80⟩,
  ⟨199, 130, 8, 10, 80⟩,
  ⟨199, 132, 8, 10, 80⟩,
  ⟨199, 133, 8, 10, 92⟩,
  ⟨199, 192, 8, 10, 80⟩,
  ⟨199, 193, 8, 12, 90⟩,
  ⟨199, 194, 8, 12, 88⟩,
  ⟨199, 196, 8, 12, 90⟩,
  ⟨199, 197, 8, 12, 84⟩,
  ⟨200, 8, 10, 10, 42⟩,
  ⟨200, 64, 10, 12, 38⟩,
  ⟨200, 72, 10, 12, 50⟩,
  ⟨200, 128, 10, 12, 38⟩,
  ⟨200, 136, 10, 12, 50⟩,
  ⟨200, 192, 8, 12, 44⟩,
  ⟨200, 200, 0, 12, 36⟩,
  ⟨201, 1, 10, 8, 48⟩,
  ⟨201, 8, 10, 8, 48⟩,
  ⟨201, 9, 10, 10, 68⟩,
  ⟨201, 64, 10, 12, 46⟩,
  ⟨201, 65, 10, 12, 68⟩,
  ⟨201, 72, 10, 12, 68⟩,
  ⟨201, 73, 10, 12, 70⟩,
  ⟨201, 128, 10, 12, 46⟩,
  ⟨201, 129, 10, 12, 68⟩,
  ⟨201, 136, 10, 12, 68⟩,
  ⟨201, 137, 10, 12, 70⟩,
  ⟨201, 192, 8, 12, 60⟩,
  ⟨201, 193, 8, 12, 62⟩,
  ⟨201, 200, 8, 12, 62⟩,
  ⟨201, 201, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange197Keys : erdos1011PriceS10A6L5StarRange197Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange197Domain 197 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange197Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange197Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange197 {R J : Nat}
    (hR : 197 ≤ R ∧ R < 202) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange197Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange197Keys erdos1011PriceS10A6L5StarRange197Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange197
