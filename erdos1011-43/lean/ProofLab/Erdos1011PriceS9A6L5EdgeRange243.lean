import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange243Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange243Table : List Erdos1011PriceWitness := [
  ⟨243, 1, 6, 6, 36⟩,
  ⟨243, 2, 6, 4, 36⟩,
  ⟨243, 16, 6, 4, 36⟩,
  ⟨243, 18, 4, 6, 60⟩,
  ⟨243, 32, 6, 6, 36⟩,
  ⟨243, 33, 4, 6, 60⟩,
  ⟨243, 34, 4, 6, 60⟩,
  ⟨243, 48, 4, 6, 60⟩,
  ⟨243, 50, 4, 6, 72⟩,
  ⟨243, 64, 6, 6, 36⟩,
  ⟨243, 65, 4, 6, 60⟩,
  ⟨243, 66, 4, 6, 60⟩,
  ⟨243, 80, 4, 6, 60⟩,
  ⟨243, 82, 4, 6, 72⟩,
  ⟨243, 96, 4, 6, 60⟩,
  ⟨243, 97, 4, 8, 72⟩,
  ⟨243, 98, 4, 8, 72⟩,
  ⟨243, 112, 4, 8, 72⟩,
  ⟨243, 114, 4, 8, 78⟩,
  ⟨243, 128, 6, 6, 36⟩,
  ⟨243, 129, 4, 6, 60⟩,
  ⟨243, 130, 4, 6, 60⟩,
  ⟨243, 144, 4, 6, 60⟩,
  ⟨243, 146, 4, 6, 72⟩,
  ⟨243, 160, 4, 6, 60⟩,
  ⟨243, 161, 4, 8, 72⟩,
  ⟨243, 162, 4, 8, 72⟩,
  ⟨243, 176, 4, 8, 72⟩,
  ⟨243, 178, 4, 8, 78⟩,
  ⟨243, 192, 4, 6, 60⟩,
  ⟨243, 193, 4, 8, 72⟩,
  ⟨243, 194, 4, 8, 72⟩,
  ⟨243, 208, 4, 8, 72⟩,
  ⟨243, 210, 4, 8, 78⟩,
  ⟨243, 224, 4, 8, 72⟩,
  ⟨243, 225, 2, 10, 78⟩,
  ⟨243, 226, 2, 10, 80⟩,
  ⟨243, 240, 2, 10, 80⟩,
  ⟨243, 242, 2, 10, 80⟩,
  ⟨244, 4, 8, 4, 38⟩,
  ⟨244, 16, 8, 4, 38⟩,
  ⟨244, 20, 6, 6, 60⟩,
  ⟨244, 32, 6, 8, 40⟩,
  ⟨244, 36, 6, 8, 60⟩,
  ⟨244, 48, 6, 8, 60⟩,
  ⟨244, 52, 6, 8, 68⟩,
  ⟨244, 64, 6, 8, 40⟩,
  ⟨244, 68, 6, 8, 60⟩,
  ⟨244, 80, 6, 8, 60⟩,
  ⟨244, 84, 6, 8, 68⟩,
  ⟨244, 96, 6, 8, 60⟩,
  ⟨244, 100, 6, 8, 70⟩,
  ⟨244, 112, 6, 8, 70⟩,
  ⟨244, 116, 6, 10, 68⟩,
  ⟨244, 128, 6, 8, 40⟩,
  ⟨244, 132, 6, 8, 60⟩,
  ⟨244, 144, 6, 8, 60⟩,
  ⟨244, 148, 6, 8, 68⟩,
  ⟨244, 160, 6, 8, 60⟩,
  ⟨244, 164, 6, 8, 70⟩,
  ⟨244, 176, 6, 8, 70⟩,
  ⟨244, 180, 6, 10, 68⟩,
  ⟨244, 192, 6, 8, 60⟩,
  ⟨244, 196, 6, 8, 70⟩,
  ⟨244, 208, 6, 8, 70⟩,
  ⟨244, 212, 6, 10, 68⟩,
  ⟨244, 224, 3, 10, 62⟩,
  ⟨244, 228, 2, 10, 62⟩,
  ⟨244, 240, 2, 10, 62⟩,
  ⟨244, 244, 0, 10, 60⟩]

theorem erdos1011PriceS9A6L5EdgeRange243Keys : erdos1011PriceS9A6L5EdgeRange243Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange243Domain 243 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange243Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange243Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange243 {R J : Nat}
    (hR : 243 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange243Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange243Keys erdos1011PriceS9A6L5EdgeRange243Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange243
