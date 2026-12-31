using SymbolicSMT
using SymbolicUtils
using Test

@testset "SAT Solver Tests" begin
    # Create symbolic variables (updated for SymbolicUtils v4)
    @syms x::Real y::Real

    # Test satisfiability with simple constraints
    @testset "Basic Satisfiability" begin
        cs = Constraints([x >= 0, y >= 0])

        # Should be satisfiable
        @test issatisfiable(x >= 0, cs) == true
        @test issatisfiable(y >= 0, cs) == true
        @test issatisfiable(x + y >= 0, cs) == true
        @test issatisfiable(x + y >= 1, cs) == true

        # Test with expressions that should be satisfiable
        @test issatisfiable(2 * x + 3 * y <= 100, cs) == true
        @test issatisfiable(x - y <= 10, cs) == true
    end

    @testset "Provability Tests" begin
        cs = Constraints([x >= 0, y >= 0])

        # Should be provable from constraints
        @test isprovable(x >= 0, cs) == true
        @test isprovable(y >= 0, cs) == true

        # Should not be provable (could be false)
        @test isprovable(x >= 1, cs) == false
        @test isprovable(x + y >= 1, cs) == false
    end

    @testset "Contradictory Constraints" begin
        # Test with contradictory constraints
        cs_contradiction = Constraints([x >= 10, x <= 5])

        # Even x >= 0 should be unsatisfiable due to contradiction
        @test issatisfiable(x >= 0, cs_contradiction) == false
        @test issatisfiable(x == 7, cs_contradiction) == false
    end

    @testset "Resolve" begin
        cs = Constraints([x >= 0])
        @test resolve(x >= 0, cs) === true
        @test resolve(x < 0, cs) === false
        @test isequal(resolve(x > 0, cs), x > 0)

        contradictory = Constraints([x >= 10, x <= 5])
        @test isequal(resolve(x >= 0, contradictory), x >= 0)
        @test resolve(true, contradictory) === true
        @test resolve(false, contradictory) === false
    end

    @testset "Complex Expressions" begin
        cs = Constraints([x >= 0, y >= 0, x + y <= 10])

        # Test complex arithmetic expressions
        @test issatisfiable(2 * x + 3 * y <= 15, cs) == true
        @test issatisfiable(x * y >= 0, cs) == true
        @test issatisfiable(-x <= 0, cs) == true
    end
end
